# Licence-date flags for the exported closure.
#
# Usage: uv run python -I licence_check.py EXPORTDIR PROJECTDIR [--derivation FILE]
#
# Prove2Me's terms, effective 2026-09-24 15:55 UTC, license public contributions under Apache-2.0; contributions made
# public before then keep their earlier status. The platform records no "made public" date, so an item is flagged
# when any of its relevant dates is earlier than the cut-off: the theorem's created_at (the statement), the chosen
# submission's created_at and accepted_at (the proof), and, for a definition bundle, its created_at.
import sys, json
EXP, PRJ = sys.argv[1], sys.argv[2]
CUT = "2026-09-24T15:55:00"
prov = json.load(open(PRJ + "/provenance.json"))
DEF = [json.loads(l) for l in open(EXP + "/definitions.jsonl")]
DERIV = sys.argv[sys.argv.index("--derivation") + 1] if "--derivation" in sys.argv else "derivation.json"
der = json.load(open(EXP + "/" + DERIV))
used = set(der["definitions"])
early = lambda d: bool(d) and d[:19] < CUT
flags = []
for p in prov:
    why = [k for k in ("created_at", "submitted_at", "accepted_at") if early(p.get(k))]
    if why:
        flags.append(dict(kind="theorem", name=p["name"], id=p["theorem_id"], visibility=p["visibility"],
                          statement_by=p["created_by"], proof_by=p["submission_author"], submission_id=p["submission_id"],
                          **{k: p.get(k) for k in ("created_at", "submitted_at", "accepted_at")}, early=why))
seen = set()
for r in DEF:
    row = r["row"]
    if not row or r["slug"] not in used or r["slug"] in seen: continue
    seen.add(r["slug"])
    if early(row.get("created_at")):
        flags.append(dict(kind="definition", name=row["definition_name"], id=row["definition_id"],
                          visibility=row.get("visibility"), statement_by=row.get("created_by_username"),
                          created_at=row.get("created_at"), early=["created_at"]))
vis = {}
for p in prov: vis[p["visibility"]] = vis.get(p["visibility"], 0) + 1
out = dict(cutoff_utc=CUT + "Z", theorems=len(prov), definitions=len(seen), visibility=vis,
           flagged=len(flags), flags=flags,
           earliest_theorem=min((p["created_at"] for p in prov if p.get("created_at")), default=None),
           earliest_acceptance=min((p["accepted_at"] for p in prov if p.get("accepted_at")), default=None))
json.dump(out, open(PRJ + "/licence_flags.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "flags"}, indent=1))
for f in flags: print(f["kind"], f["name"], f.get("created_at"), f.get("accepted_at"), f["early"])
