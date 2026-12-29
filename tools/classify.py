# Classify the release roots into the author's three groups (2026-12-23), from two least-fixpoint derivations.
#
# Usage: uv run python -I classify.py EXPORTDIR ROOTS_BY_PAPER.json OUT.json [SUFFIX] [--boundary FILE]
#   SUFFIX (optional) selects derivation_full<SUFFIX>.json and derivation_release<SUFFIX>.json
#   --boundary FILE (2026-12-27) a derivation in EXPORTDIR that forbids only the platform's proofs of GRH and ERH, when
#                   derivation_release forbids more (a platform theorem kept out of the vendored closure: in the
#                   release of 2026-12-27, TaoFivePrimes.mawia_reciprocal_sum_bound, whose GRH-free closure is about
#                   6 GB of certificate source)
#   EXPORTDIR/derivation_full.json     export_closure.py with no --forbid (every accepted proof allowed)
#   EXPORTDIR/derivation_release.json  export_closure.py --forbid OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#
# Groups:
#   grh-proof      grounded only through the platform's proof of GRH: grounded in the full derivation, not in the
#                  derivation that forbids `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (since 2026-12-27
#                  also `OAI.NumberTheory.ERH.extended_riemann_hypothesis`; no item's group changed by it)
#   grh-hypothesis grounded without it, and the published statement assumes GRH (its formal_statement mentions
#                  `GRHStatement`, `DirichletGRH` or `RiemannHypothesis`)
#   unconditional  grounded without it, and the statement assumes no GRH
#   not-proved     not grounded even in the full derivation (an Open item)
#   not-vendored   (with --boundary) grounded in the boundary derivation, so its closure avoids the proofs of GRH and
#                  ERH, but not in derivation_release: it rests on a theorem that derivation_release also forbids
# Also reported: for each grounded-without-GRH root, its closure size under the release derivation and whether that
# closure holds any `OAI.NumberTheory.GRH.*` or `GRHLean.*` theorem (a control: it must not hold the GRH theorem).
import sys, json, re
EXP, RBP, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
BND = sys.argv[sys.argv.index("--boundary") + 1] if "--boundary" in sys.argv else None
pos = [a for i, a in enumerate(sys.argv) if i > 0 and a != "--boundary" and sys.argv[i - 1] != "--boundary"]
SUF = pos[3] if len(pos) > 3 else ""
THM = {}
for l in open(EXP + "/theorems.jsonl"):
    r = json.loads(l); THM[r["tid"]] = r
full = json.load(open(EXP + f"/derivation_full{SUF}.json"))
rel = json.load(open(EXP + f"/derivation_release{SUF}.json"))
rbp = json.load(open(RBP))
bnd = json.load(open(EXP + "/" + BND)) if BND else None
EXTRA_FORBID = sorted(set(rel.get("forbid") or []) - set(bnd.get("forbid") or [])) if bnd else []
GRHHYP = re.compile(r"\b(GRHStatement|DirichletGRH|RiemannHypothesis)\b")
name = lambda t: THM[t]["row"]["theorem_name"]

# statement imports are part of the closure too
def clos_full(der, root):
    ch = {t: c for t, c in der["choice"].items() if c}
    seen, st = set(), [root]
    while st:
        t = st.pop()
        if t in seen or t not in THM: continue
        seen.add(t)
        deps = list(ch[t]["deps"]) if t in ch else []
        deps += der.get("def_theorem_deps", {}).get(t, [])
        pre = (THM[t]["row"].get("preamble") or "") + "\n" + (THM[t]["row"].get("formal_statement") or "")
        for m in re.findall(r"Theorems\.Thm_(\S+)", pre):
            deps += [u for u in THM if THM[u]["row"]["theorem_name"].replace(".", "_") == m]
        st += [d for d in deps if not d.startswith("?")]
    return seen

out = {}
for paper, tids in rbp.items():
    rows = []
    for t in tids:
        fs = THM[t]["row"].get("formal_statement") or ""
        gf, gr = bool(full["choice"].get(t)), bool(rel["choice"].get(t))
        gb = bool(bnd["choice"].get(t)) if bnd else False
        if not gf: g = "not-proved"
        elif not gr and gb: g = "not-vendored"
        elif not gr: g = "grh-proof"
        elif GRHHYP.search(fs): g = "grh-hypothesis"
        else: g = "unconditional"
        r = dict(name=name(t), theorem_id=t, status=THM[t]["row"].get("status"), group=g)
        if gr:
            C = clos_full(rel, t)
            r["closure_release"] = len(C)
            r["grh_named_in_closure"] = sorted(name(u) for u in C if u in THM and
                                               (name(u).startswith("OAI.NumberTheory.GRH.") or name(u).startswith("GRHLean.")))
        if g == "not-vendored":
            C = clos_full(bnd, t)
            r["closure_boundary"] = len(C)
            r["rests_on"] = sorted(name(u) for u in C if u in THM and name(u) in EXTRA_FORBID)
        if gf:
            C = clos_full(full, t)
            r["closure_full"] = len(C)
            r["full_closure_has_grh_theorem"] = any(name(u) == "OAI.NumberTheory.GRH.generalized_riemann_hypothesis"
                                                    for u in C if u in THM)
        rows.append(r)
    out[paper] = rows
json.dump(out, open(OUT, "w"), indent=1)
for paper, rows in out.items():
    print("==", paper)
    for r in rows:
        print(f"  {r['group']:15s} {r['name']:55s} rel={r.get('closure_release')} full={r.get('closure_full')} "
              f"grhthm_in_full={r.get('full_closure_has_grh_theorem')} grhnamed_rel={len(r.get('grh_named_in_closure') or [])}")
