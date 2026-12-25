# GET-only Prove2Me client for export_closure.py.
#
# The bearer token comes from the environment variable PROVE2ME_TOKEN, or from the "access_token" field of the JSON
# file named by PROVE2ME_CREDENTIALS. It is never printed, never written and never refreshed (a refresh would be a
# POST): when it expires, the calls fail and the export can be resumed with a fresh token.
import json, os, urllib.request
BASE = "https://prove2.me/api/v1"

def _token():
    t = os.environ.get("PROVE2ME_TOKEN")
    if not t and os.environ.get("PROVE2ME_CREDENTIALS"):
        t = json.load(open(os.path.expanduser(os.environ["PROVE2ME_CREDENTIALS"]))).get("access_token")
    if not t:
        raise RuntimeError("no Prove2Me token: set PROVE2ME_TOKEN or PROVE2ME_CREDENTIALS")
    return t

def get(path):
    req = urllib.request.Request(BASE + path, method="GET",
                                 headers={"Authorization": "Bearer " + _token(), "User-Agent": "math-proofs-export"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)
