# Cheap checks of the laid-out release (nothing is compiled), run after check_structure.py on lean/vendor.
#
# Usage: uv run python -I check_release.py CLONE
# 1. Every import of lean/MathProofs/**, lean/Check.lean and lean/Statements/** resolves: to a module under
#    lean/vendor/ or lean/MathProofs/, or (for Statements) to Mathlib only.
# 2. For each duplicate-name pair found by check_structure.py (lean/vendor/structure_check.json is not shipped; pass
#    its path as the second argument), the self-standing items whose statement module imports, transitively, both
#    members of the pair: the items a full build would stop at.
# 4. With the licence flags of licence_check.py as the fourth argument: for each self-standing item, the flagged
#    (pre-2026-09-24) theorems and definition bundles in its import closure.
# 3. Each prove2me/*/submitted/<Name>.lean is byte-identical to the export's solution text of the submission that
#    manifest.json names (needs EXPORTDIR as the third argument).
import sys, os, re, json, glob, hashlib
CLONE = sys.argv[1]; SC = sys.argv[2] if len(sys.argv) > 2 else None; EXP = sys.argv[3] if len(sys.argv) > 3 else None
L = CLONE + "/lean"
IMP = re.compile(r"^\s*import\s+(\S+)")
mods = {}
for root in ("vendor", "."):
    base = L + "/" + root
    for f in glob.glob(base + "/**/*.lean", recursive=True):
        rel = os.path.relpath(f, base)
        if root == "." and (rel.startswith("vendor/") or rel == "lakefile.lean" or rel.startswith(".lake")): continue
        mods[rel[:-5].replace("/", ".")] = f
def imports(f):
    out = []
    for line in open(f):
        m = IMP.match(line)
        if m: out.append(m.group(1))
        elif line.strip() and not line.startswith("--") and not line.startswith("/-") and out: break
    return out
G = {m: imports(f) for m, f in mods.items()}
bad = []
for m, ims in G.items():
    if not (m.startswith("MathProofs") or m.startswith("Check") or m.startswith("Statements")): continue
    for i in ims:
        if m.startswith("Statements"):
            if not i.startswith("Mathlib"): bad.append((m, i))
        elif i not in mods: bad.append((m, i))
print("unresolved or non-Mathlib imports in MathProofs/Check/Statements:", bad or 0)
def reach(m, memo={}):
    if m in memo: return memo[m]
    memo[m] = set()
    r = {m}
    for i in G.get(m, []):
        if i in mods: r |= reach(i)
    memo[m] = r; return r
selfmods = [m for m in G if m.startswith("MathProofs.") and m.count(".") >= 2]
res = {"unresolved": bad, "pairs": []}
if SC:
    sc = json.load(open(SC))
    for c in sc["duplicate_conflicts"]:
        a, b = c["modules"]
        hit = sorted(m for m in selfmods if a in reach(m) and b in reach(m))
        res["pairs"].append(dict(modules=c["modules"], names=c["names"], self_standing_items_affected=hit))
        print(f"pair {a} / {b}: {len(c['names'])} names; {len(hit)} self-standing items affected:",
              " ".join(h.split('.', 1)[1] for h in hit))
    ok = [m for m in selfmods if not any(m in p["self_standing_items_affected"] for p in res["pairs"])]
    res["self_standing_items_unaffected"] = sorted(ok)
    print(f"self-standing items whose import closure holds no duplicate pair: {len(ok)} of {len(selfmods)}")
if EXP:
    nbad, n, notexp = 0, 0, []
    for man in glob.glob(CLONE + "/prove2me/*/manifest.json"):
        M = json.load(open(man)); d = os.path.dirname(man)
        for r in M["items"] + M["helpers"]:
            f = f"{d}/submitted/{r['name']}.lean"
            if not os.path.exists(f): continue
            g = f"{EXP}/solutions/{r['used_submission']}.lean"
            # the export fetches ACCEPTED proofs only; a SKETCH_ACCEPTED file (Williams-variants, 2026-12-24) is not in it
            if not os.path.exists(g): notexp.append(r["name"]); continue
            n += 1
            if open(f, "rb").read() != open(g, "rb").read(): nbad += 1
    print(f"submitted files byte-identical to the exported solution text: {n - nbad} of {n}; "
          f"not in the export (no accepted proof): {len(notexp)}", " ".join(notexp))
    res["submitted_identical"] = [n - nbad, n]
    res["submitted_not_in_export"] = notexp
LF = sys.argv[4] if len(sys.argv) > 4 else None
if LF:
    fl = json.load(open(LF))["flags"]
    fmods = {("Theorems.Thm_" if f["kind"] == "theorem" else "Definitions.Def_") + f["name"].replace(".", "_"): f["name"]
             for f in fl}
    per = {}
    for m in sorted(selfmods):
        hit = sorted(fmods[x] for x in reach(m) if x in fmods)
        per[m] = hit
    res["licence_flags_per_item"] = per
    free = [m for m, h in per.items() if not h]
    print(f"self-standing items with no pre-cut-off item in their closure: {len(free)} of {len(per)}:",
          " ".join(m.split('.', 1)[1] for m in free))
    for m, h in per.items():
        if h: print(f"  {m.split('.', 1)[1]}: {len(h)} flagged")
json.dump(res, open(os.path.join(os.path.dirname(SC) if SC else ".", "release_check.json"), "w"), indent=1)
