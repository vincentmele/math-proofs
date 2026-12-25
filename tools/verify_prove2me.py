#!/usr/bin/env python3
# Re-read, by GET requests only, the Prove2Me status of every item listed in prove2me/*/manifest.json, and
# optionally check that each file in prove2me/*/submitted/ is byte-identical to the accepted solution on Prove2Me.
#
# usage: python3 -I tools/verify_prove2me.py [--solutions] [--credentials FILE] [--out FILE]
#
# Authentication: the bearer token is read from the environment variable PROVE2ME_TOKEN, or from the
# "access_token" field of the JSON file given by --credentials. It is never printed, never written and never
# refreshed: this script sends GET requests only. Many items of the two missions were private when the repository
# was assembled; without access to them the platform answers 403 or 404, and the script reports that as such.
#
# Checks:
#   status     GET /api/v1/theorems/<id>: the theorem's status (expected "Proved", except where manifest.json says
#              otherwise) and visibility
#   solutions  GET /api/v1/submissions/<id>/solution: SHA-256 of the returned text equals that of submitted/<name>.lean
import sys, os, json, glob, hashlib, time, urllib.request, urllib.error

BASE = "https://prove2.me/api/v1"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
args = sys.argv[1:]
def opt(flag):
    return args[args.index(flag) + 1] if flag in args else None
TOKEN = os.environ.get("PROVE2ME_TOKEN")
if not TOKEN and opt("--credentials"):
    TOKEN = json.load(open(os.path.expanduser(opt("--credentials")))).get("access_token")
if not TOKEN:
    sys.exit("no token: set PROVE2ME_TOKEN or pass --credentials FILE")

def get(path):
    req = urllib.request.Request(BASE + path, method="GET",
                                 headers={"Authorization": "Bearer " + TOKEN, "User-Agent": "math-proofs-verify"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                return r.status, json.load(r)
        except urllib.error.HTTPError as e:
            if e.code in (401, 403, 404): return e.code, None
            err = e
        except Exception as e:
            err = e
        time.sleep(2 * (attempt + 1))
    return "error: " + repr(err)[:100], None

report, problems = [], 0
for man in sorted(glob.glob(ROOT + "/prove2me/*/manifest.json")):
    M = json.load(open(man)); d = os.path.dirname(man)
    print(f"== {os.path.relpath(d, ROOT)}  mission {M['mission_id']}")
    for r in M["items"] + M["helpers"]:
        code, row = get(f"/theorems/{r['theorem_id']}")
        status = (row or {}).get("status"); vis = (row or {}).get("visibility")
        want = r.get("status_at_export") or "Proved"
        ok = status == want
        line = dict(name=r["name"], theorem_id=r["theorem_id"], http=code, status=status, visibility=vis,
                    expected=want, ok=ok)
        if "--solutions" in args and r.get("used_submission"):
            f = f"{d}/submitted/{r['name']}.lean"
            if os.path.exists(f):
                c2, sol = get(f"/submissions/{r['used_submission']}/solution")
                text = (sol or {}).get("content")
                same = text is not None and hashlib.sha256(text.encode()).hexdigest() == \
                    hashlib.sha256(open(f, "rb").read()).hexdigest()
                line.update(solution_http=c2, solution_identical=same)
                ok = ok and same
        problems += not ok
        report.append(line)
        print(f"  {'ok ' if ok else 'BAD'} {r['name']}: {status} ({vis}, HTTP {code})"
              + (f", solution identical: {line.get('solution_identical')}" if "solution_identical" in line else ""))
if opt("--out"):
    json.dump(report, open(opt("--out"), "w"), indent=1)
print(f"{len(report)} items read, {problems} not as expected")
sys.exit(1 if problems else 0)
