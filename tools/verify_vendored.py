# Re-read, by GET requests only, the platform's current texts of vendored theorems and definition bundles, and compare
# them with the export that the vendored files were generated from (2026-12-27).
#
# Usage: python3 -I verify_vendored.py EXPORTDIR DERIVATION.json OUT.json NAME [NAME ...]
#   NAME   a theorem name; its whole closure under DERIVATION (chosen proofs, statement imports, the theorems that its
#          definition bundles import) and every definition bundle that closure imports are checked
# For each theorem: GET /theorems/<id> (status, preamble and formal_statement equal to the export's record),
# GET /theorems/<id>/submissions?status=ACCEPTED (the chosen submission is still ACCEPTED and not deprecated), and
# GET /submissions/<sid>/solution (the text equals the export's solution file). For each bundle: GET
# /definitions/<id> (the definition text equals the export's record). Token as in p2m_get.py; nothing is written to
# the platform.
import sys, os, json, re, hashlib
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p2m_get import get

EXP, DER, OUT = sys.argv[1:4]; names = sys.argv[4:]
D = json.load(open(EXP + "/" + DER)) if not os.path.isabs(DER) else json.load(open(DER))
THM, DEF, SOLI = {}, {}, {}
for l in open(EXP + "/theorems.jsonl"):
    r = json.loads(l); THM[r["tid"]] = r
for l in open(EXP + "/definitions.jsonl"):   # keep only the import lines and a hash: the file can be gigabytes
    r = json.loads(l); row = r.get("row")
    if row:
        txt = row.get("definition") or ""
        DEF[r["slug"]] = dict(row=dict(definition_name=row["definition_name"], definition_id=row["definition_id"],
                                       definition="\n".join(x for x in txt.splitlines() if x.strip().startswith("import")),
                                       sha=hashlib.sha256(txt.encode()).hexdigest()))
    elif r["slug"] not in DEF:
        DEF[r["slug"]] = r
for l in open(EXP + "/solutions.jsonl"):
    r = json.loads(l); SOLI[r["sid"]] = r["imports"]
slug = lambda n: n.replace(".", "_")
BYSLUG = {slug(r["row"]["theorem_name"]): t for t, r in THM.items()}
BYNAME = {r["row"]["theorem_name"]: t for t, r in THM.items()}
ch = {t: c for t, c in D["choice"].items() if c}

def def_imports(text):
    return re.findall(r"Definitions\.Def_(\S+)", "\n".join(l for l in text.splitlines() if l.strip().startswith("import")))

def closure(root):
    seen, st = set(), [root]
    while st:
        t = st.pop()
        if t in seen or t not in THM: continue
        seen.add(t)
        deps = list(ch[t]["deps"]) if t in ch else []
        deps += D.get("def_theorem_deps", {}).get(t, [])
        pre = (THM[t]["row"].get("preamble") or "") + "\n" + THM[t]["row"]["formal_statement"]
        deps += [BYSLUG[m] for m in re.findall(r"Theorems\.Thm_(\S+)", pre) if m in BYSLUG]
        st += [d for d in deps if not d.startswith("?")]
    ds, dq = set(), []
    for t in seen:
        pre = (THM[t]["row"].get("preamble") or "") + "\n" + THM[t]["row"]["formal_statement"]
        dq += def_imports(pre)
        if t in ch:
            dq += [m[len("Definitions.Def_"):] for m in SOLI.get(ch[t]["sid"], []) if m.startswith("Definitions.Def_")]
    while dq:
        d = dq.pop()
        if d in ds: continue
        ds.add(d)
        if DEF.get(d, {}).get("row"): dq += def_imports(DEF[d]["row"]["definition"])
    return seen, ds

T, DS = set(), set()
for n in names:
    s, d = closure(BYNAME[n]); T |= s; DS |= d

def check_theorem(t):
    r = THM[t]; nm = r["row"]["theorem_name"]; out = dict(name=nm, theorem_id=t, problems=[])
    try:
        row = get(f"/theorems/{t}")
        out["status"] = row.get("status"); out["visibility"] = row.get("visibility")
        if row.get("status") != "Proved": out["problems"].append("status " + str(row.get("status")))
        for k in ("preamble", "formal_statement"):
            if (row.get(k) or "") != (r["row"].get(k) or ""): out["problems"].append(k + " differs")
        if t in ch:
            sid = ch[t]["sid"]; out["submission_id"] = sid
            subs = get(f"/theorems/{t}/submissions?status=ACCEPTED"); subs = subs.get("submissions", subs)
            s = next((x for x in subs if x.get("id") == sid), None)
            if not s or s.get("status") != "ACCEPTED" or s.get("deprecated_at"):
                out["problems"].append("chosen submission no longer ACCEPTED or deprecated")
            out["accepted_now"] = len([x for x in subs if x.get("status") == "ACCEPTED" and not x.get("deprecated_at")])
            out["accepted_in_export"] = len(r["accepted"])
            c = get(f"/submissions/{sid}/solution")["content"]
            if c.encode() != open(f"{EXP}/solutions/{sid}.lean", "rb").read(): out["problems"].append("solution text differs")
        else:
            out["problems"].append("no chosen proof in the derivation")
    except Exception as e:
        out["problems"].append("GET failed: " + repr(e)[:120])
    return out

def check_definition(d):
    r = DEF[d]["row"]; out = dict(name=r["definition_name"], definition_id=r["definition_id"], problems=[])
    try:
        row = get(f"/definitions/{r['definition_id']}")
        if hashlib.sha256((row.get("definition") or "").encode()).hexdigest() != r["sha"]:
            out["problems"].append("definition differs")
        out["visibility"] = row.get("visibility")
    except Exception as e:
        out["problems"].append("GET failed: " + repr(e)[:120])
    return out

with ThreadPoolExecutor(4) as ex:
    rt = list(ex.map(check_theorem, sorted(T, key=lambda t: THM[t]["row"]["theorem_name"])))
    rd = list(ex.map(check_definition, sorted(d for d in DS if DEF.get(d, {}).get("row"))))
bad = [x for x in rt + rd if x["problems"]]
json.dump(dict(roots=names, theorems=rt, definitions=rd, problems=len(bad)), open(OUT, "w"), indent=1)
print(f"theorems {len(rt)}, definition bundles {len(rd)}, with a problem {len(bad)}")
for x in bad: print("  ", x["name"], x["problems"])
newer = [x["name"] for x in rt if x.get("accepted_now", 0) != x.get("accepted_in_export", 0)]
print(f"theorems whose number of accepted proofs changed since the export: {len(newer)}", " ".join(newer[:20]))
sys.exit(1 if bad else 0)
