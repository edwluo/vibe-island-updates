"""Build the next update feed from one release request, or refuse it.

Consumes: one JSON request and the last published site directory.
Produces: that directory with exactly one item added or removed, plus a record.
A refusal raises Refused and changes nothing. Nothing here reads a hand-edited feed.
"""
import argparse
import base64
import email.utils
import hashlib
import http.client
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET

PUBLIC_KEY = "azV825pZzQ22VWTfgzGCfTM4KwNYZuzGUIcQ01+5aIE="
CDN = "https://dl.vibeisland.app"
NS = "http://www.andymatuschak.org/xml-namespaces/sparkle"
S = "{" + NS + "}"
LOCALES = ("en", "zh-Hans", "zh-Hant", "ja", "ko", "fr", "de", "es", "pt-BR", "ru", "he")
LINK_LANG = {"es": "es-419"}
ROLLOUTS = {"regular": 14400, "hotfix": 3600, "everyone": None}
VERSION = re.compile(r"(\d+)\.(\d+)\.(\d+)(?:b(\d+))?")
ITEM = re.compile(r"        <item>.*?        </item>", re.S)
# Every stable or beta build must arrive with these already proven.
REQUIRED = ("freeze", "build", "notarize", "publishable", "tests", "signature", "upgrade",
            "remote-agents", "symbols", "tag", "objects")
DEBT_ALLOWED = {"symbols"}


class Refused(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Refused(message)


def version_key(value):
    found = VERSION.fullmatch(value or "")
    need(found, f"invalid version: {value!r}")
    major, minor, patch, beta = found.groups()
    return int(major), int(minor), int(patch), int(beta) if beta else float("inf")


def is_beta(version):
    return version_key(version)[3] != float("inf")


# ---------------------------------------------------------------- feed text
def versions(text):
    return re.findall(r"<sparkle:version>\s*([^<\s]+)\s*</sparkle:version>", text)


def undated(text):
    return re.sub(r"<pubDate>[^<]*</pubDate>", "<pubDate></pubDate>", text.strip("\n"))


def item_for(text, version):
    hits = [block for block in ITEM.findall(text) if version in versions(block)]
    need(len(hits) <= 1, f"feed holds {version} more than once")
    return hits[0] if hits else None


def insert_item(text, item, version):
    if version in versions(text):
        raise ValueError(f"appcast already contains {version}")
    anchor = "        <item>"
    if anchor in text:
        return text.replace(anchor, item.strip("\n") + "\n\n" + anchor, 1)
    if "    </channel>" in text:
        return text.replace("    </channel>", item.strip("\n") + "\n    </channel>", 1)
    raise ValueError("appcast item anchor missing")


def remove_item(text, version):
    """Remove exactly one item; every other byte stays, or the call fails."""
    hits = [m for m in ITEM.finditer(text) if version in versions(m.group(0))]
    if len(hits) != 1:
        raise ValueError(f"expected exactly one item for {version}, found {len(hits)}")
    start, end = hits[0].span()
    after = text[end:]
    if after.startswith("\n\n"):
        end += 2
    elif after.startswith("\n"):
        end += 1
        if text[:start].endswith("\n\n"):
            start -= 1
    result = text[:start] + text[end:]
    expected = versions(text)
    expected.remove(version)
    if versions(result) != expected or result.count("<item>") != text.count("<item>") - 1:
        raise ValueError(f"removing {version} would also change other items; fix the feed indentation by hand")
    return result


# ------------------------------------------------- Ed25519 verification (RFC 8032)
P = 2 ** 255 - 19
L = 2 ** 252 + 27742317777372353535851937790883648493
D = -121665 * pow(121666, P - 2, P) % P


def _add(a, b):
    m, n = (a[1] - a[0]) * (b[1] - b[0]) % P, (a[1] + a[0]) * (b[1] + b[0]) % P
    c, d = 2 * a[3] * b[3] * D % P, 2 * a[2] * b[2] % P
    e, f, g, h = n - m, d - c, d + c, n + m
    return e * f % P, g * h % P, f * g % P, e * h % P


def _mul(scalar, point):
    total = (0, 1, 1, 0)
    while scalar:
        if scalar & 1:
            total = _add(total, point)
        point = _add(point, point)
        scalar >>= 1
    return total


def _decode(raw):
    y = int.from_bytes(raw, "little")
    sign, y = y >> 255, y & ((1 << 255) - 1)
    need(y < P, "malformed curve point")
    square = (y * y - 1) * pow(D * y * y + 1, P - 2, P) % P
    x = pow(square, (P + 3) // 8, P)
    if (x * x - square) % P:
        x = x * pow(2, (P - 1) // 4, P) % P
    need((x * x - square) % P == 0, "malformed curve point")
    if x & 1 != sign:
        x = P - x
    return x, y, 1, x * y % P


BASE = _decode((4 * pow(5, P - 2, P) % P).to_bytes(32, "little"))


def verify_signature(message, signature, public_key=None):
    try:
        key, sig = (base64.b64decode(v, validate=True) for v in (public_key or PUBLIC_KEY, signature))
    except ValueError:
        raise Refused("malformed signature")
    need(len(key) == 32 and len(sig) == 64, "malformed signature")
    s = int.from_bytes(sig[32:], "little")
    need(s < L, "malformed signature")
    h = int.from_bytes(hashlib.sha512(sig[:32] + key + message).digest(), "little") % L
    left, right = _mul(s, BASE), _add(_decode(sig[:32]), _mul(h, _decode(key)))
    need((left[0] * right[2] - right[0] * left[2]) % P == 0
         and (left[1] * right[2] - right[1] * left[2]) % P == 0, "signature does not verify")


# ---------------------------------------------------------------- downloads
def download(url):
    headers = {"User-Agent": "vibe-island-release-gate", "Cache-Control": "no-cache"}
    if url.startswith(f"{CDN}/release-notes/"):
        # Request the original bytes, not the CDN's browser view with analytics.
        headers["Accept"] = "*/*"
    request = urllib.request.Request(url, headers=headers)
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=120) as response:
                return response.read()
        except (OSError, http.client.HTTPException) as error:
            # A missing file stays missing; a dropped connection deserves another try.
            missing = isinstance(error, urllib.error.HTTPError) and error.code < 500
            if missing or attempt == 3:
                raise Refused(f"cannot download {url}: {error}")
            time.sleep(2 ** attempt)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def embedded_manifests(dmg):
    """Read the signed helper manifests out of the installer itself, never from the request."""
    with tempfile.TemporaryDirectory() as directory:
        image, mount = Path(directory) / "app.dmg", Path(directory) / "mnt"
        image.write_bytes(dmg)
        mount.mkdir()
        attached = subprocess.run(["hdiutil", "attach", "-quiet", "-readonly", "-nobrowse", "-mountpoint",
                                   str(mount), str(image)], capture_output=True, text=True)
        need(attached.returncode == 0, f"installer does not mount: {attached.stderr.strip()}")
        try:
            root = mount / "Vibe Island.app/Contents/Resources/RemoteAgent"
            found = sorted(root.rglob("manifest.json"))
            return [(p.read_bytes(), p.with_name("manifest.sig").read_text().strip()) for p in found]
        except OSError as error:
            raise Refused(f"unreadable helper manifest: {error}")
        finally:
            subprocess.run(["hdiutil", "detach", "-quiet", "-force", str(mount)], check=False)


def check_helpers(dmg, fetch, manifests):
    found = manifests(dmg)
    need(found, "installer carries no helper manifest")
    for raw, signature in found:
        verify_signature(raw, signature)
        manifest = json.loads(raw)
        need(manifest.get("assets"), "helper manifest lists nothing")
        for asset in manifest["assets"]:
            url = f"{CDN}/remote-agent/{manifest['agentVersion']}/{asset['fileName']}"
            need(asset.get("url") == url, f"unexpected helper address: {asset.get('url')}")
            data = fetch(url + "?app_version=release-tool&capability=ssh-config-safe-v1")
            need(sha256(data) == asset["sha256"], f"helper differs from the signed manifest: {asset['fileName']}")


# ---------------------------------------------------------------- requests
def check_item(request):
    """The item must say exactly what the request says, in the one shape we publish."""
    version, item = request["version"], request["item"]
    rollout, critical = request["rollout"], request["critical"]
    need(rollout in ROLLOUTS and isinstance(critical, bool), "unknown rollout")
    need(not (critical and rollout != "everyone"), "a critical update cannot also be phased")
    need(not (critical and is_beta(version)), "a beta cannot be critical")
    need(ITEM.fullmatch(item.strip("\n")), "request item has an unexpected shape")
    try:
        nodes = ET.fromstring(f'<r xmlns:sparkle="{NS}">{item}</r>').findall("item")
    except ET.ParseError as error:
        raise Refused(f"item is not valid XML: {error}")
    need(len(nodes) == 1, "expected one item")
    node = nodes[0]
    need(not (node.findtext("pubDate") or "").strip(), "the publish date is set here, not by the request")
    for tag in ("version", "shortVersionString"):
        need(node.findtext(S + tag) == version, f"item {tag} differs from the request")
    allowed = {"title", "pubDate", "description", "enclosure", S + "version", S + "shortVersionString",
               S + "channel", S + "criticalUpdate", S + "phasedRolloutInterval",
               S + "minimumSystemVersion", S + "releaseNotesLink"}
    need({child.tag for child in node} <= allowed, "item carries an unknown element")
    need(node.findtext(S + "channel") == ("beta" if is_beta(version) else None), "item channel differs from the version")
    need((node.find(S + "criticalUpdate") is not None) == critical, "item and request disagree on critical")
    interval = None if is_beta(version) else ROLLOUTS[rollout]
    need(node.findtext(S + "phasedRolloutInterval") == (str(interval) if interval else None),
         "item and request disagree on the rollout")
    links = {link.get("{http://www.w3.org/XML/1998/namespace}lang"): link.text for link in node.findall(S + "releaseNotesLink")}
    need(links == {LINK_LANG.get(name, name): f"{CDN}/release-notes/{version}/{name}.html" for name in LOCALES},
         "item release-note links are incomplete")
    enclosures = node.findall("enclosure")
    need(len(enclosures) == 1, "expected one enclosure")
    enclosure = enclosures[0]
    need(enclosure.get("url") == f"{CDN}/VibeIsland-{version}.dmg", "unexpected installer address")
    need(enclosure.get("length") == str(request["dmg_length"]), "item and request disagree on the length")
    return enclosure.get(S + "edSignature") or ""


def check_steps(request):
    steps = request.get("steps") or {}
    for name in REQUIRED:
        result = steps.get(name)
        need(result == "pass" or (result == "debt" and name in DEBT_ALLOWED), f"step not proven: {name} ({result or 'missing'})")


def record_path(site, version):
    return site / "records" / f"{version}.json"


def publish(site, request, now, fetch=download, manifests=embedded_manifests):
    version = request["version"]
    key = version_key(version)
    feed_path = site / "appcast.xml"
    feed = feed_path.read_text(encoding="utf-8")
    record = record_path(site, version)
    if record.exists():
        need(json.loads(record.read_text())["state"] == "published", f"{version} was withdrawn; use a higher version")
    check_steps(request)
    signature = check_item(request)
    existing = item_for(feed, version)
    if existing is not None:
        need(undated(existing) == undated(request["item"]), f"{version} is already published with other contents")
        return False
    # The feed still lists a few old names such as 1.0.38-beta.1; they predate this format and order nothing.
    names = versions(feed) + [p.stem for p in (site / "records").glob("*.json")]
    past = [version_key(v) for v in names if VERSION.fullmatch(v)]
    same_line = [k for k in past if (k[3] == float("inf")) != is_beta(version)]
    need(all(key > other for other in same_line), f"{version} is not newer than every earlier release")
    dmg = fetch(f"{CDN}/VibeIsland-{version}.dmg")
    need(len(dmg) == request["dmg_length"] and sha256(dmg) == request["dmg_sha256"], "public installer differs from the tested one")
    verify_signature(dmg, signature)
    check_helpers(dmg, fetch, manifests)
    notes = request.get("notes") or {}
    need(set(notes) == set(LOCALES), "release notes are incomplete")
    for name in LOCALES:
        need(sha256(fetch(f"{CDN}/release-notes/{version}/{name}.html")) == notes[name], f"public release notes differ: {name}")
    item = re.sub(r"<pubDate>[^<]*</pubDate>", f"<pubDate>{now}</pubDate>", request["item"], count=1)
    write(site, insert_item(feed, item, version), version, dict(
        version=version, state="published", commit=request["commit"], dmg_sha256=request["dmg_sha256"],
        approval=request["approval"], rollout=request["rollout"], critical=request["critical"],
        steps=request["steps"], published_at=now))
    return True


def withdraw(site, request, now):
    """Only removes. It needs no download, so a broken installer can never block it."""
    version = request["version"]
    version_key(version)
    feed = (site / "appcast.xml").read_text(encoding="utf-8")
    record = record_path(site, version)
    old = json.loads(record.read_text()) if record.exists() else {"version": version}
    if version not in versions(feed):
        need(old.get("state") == "withdrawn", f"{version} is not in the feed")
        return False
    write(site, remove_item(feed, version), version, dict(old, state="withdrawn", withdrawn_at=now))
    return True


def write(site, feed, version, record):
    ET.fromstring(feed.encode("utf-8"))
    (site / "records").mkdir(exist_ok=True)
    (site / "appcast.xml").write_text(feed, encoding="utf-8")
    record["feed_sha256"] = sha256(feed.encode("utf-8"))
    record_path(site, version).write_text(json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (site / "records" / "FEED_SHA256").write_text(record["feed_sha256"] + "\n", encoding="utf-8")


def check_site(site):
    """Refuse to build on a feed that did not come from this program."""
    marker = site / "records" / "FEED_SHA256"
    need(marker.is_file(), "published site has no record of its last feed")
    need(marker.read_text().strip() == sha256((site / "appcast.xml").read_bytes()),
         "published feed was edited by hand; restore it from the last record first")


def adopt(site):
    """One-time start: carry the live feed over byte for byte."""
    feed = (site / "appcast.xml").read_bytes()
    ET.fromstring(feed)
    (site / "records").mkdir(exist_ok=True)
    (site / "records" / "FEED_SHA256").write_text(sha256(feed) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("publish", "withdraw", "redeploy", "adopt"))
    parser.add_argument("--site", type=Path, required=True)
    parser.add_argument("--request", type=Path)
    args = parser.parse_args()
    if args.action == "adopt":
        adopt(args.site)
        return
    now = email.utils.formatdate(usegmt=True)
    try:
        check_site(args.site)
        if args.action == "redeploy":
            print("redeploying the published site unchanged")
            return
        request = json.loads(args.request.read_text(encoding="utf-8"))
        changed = (publish if args.action == "publish" else withdraw)(args.site, request, now)
    except (Refused, KeyError, TypeError, ValueError) as error:
        print(f"REFUSED: {error if not isinstance(error, KeyError) else f'request lacks {error}'}", file=sys.stderr)
        sys.exit(1)
    print(f"{args.action} {request['version']}: {'feed updated' if changed else 'already done, redeploying'}")


if __name__ == "__main__":
    main()
