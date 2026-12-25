# Turn the export of export_closure.py into an ordinary Lake project (source tree only; nothing is built here).
#
# Usage: uv run python -I generate_lake.py EXPORTDIR PROJECTDIR [--derivation FILE] [--vendor-only]
#   --derivation FILE  derivation file in EXPORTDIR (default derivation.json)
#   --vendor-only      write only the generated closure (Definitions/, Proofs/, Theorems/, P2MRelease/,
#                      provenance.json, generate_report.json) into PROJECTDIR; the lakefile, Check.lean and the
#                      statements files are then written by release_layout.py (the public release, 2026-12-23)
#
# Layout written to PROJECTDIR:
#   lean-toolchain, lakefile.lean, lake-manifest.json  (Lean v4.33.1, Mathlib 0df444a, autoImplicit false)
#   P2MRelease/Close.lean        the tactic `p2m_close e`: revert every hypothesis, then `exact e` (meta code only)
#   Definitions/Def_<name>.lean  each platform definition bundle, verbatim, except the documented renames (RENAMES
#                                below; owner's decision of 2026-12-23) that remove two duplicate-name pairs
#   CHANGES-FROM-PROVE2ME.md     every such rename: module, original and new name, reason, Prove2Me id, edited lines
#   Proofs/Sol_<slug>.lean       the chosen ACCEPTED solution of theorem <name>, with three mechanical edits:
#                                  (1) `theorem solution` is renamed `_root_.P2MRelease.sol_<slug>` (when a text
#                                      declares a second, namespaced `theorem solution` as a helper of the root one,
#                                      only the root one is renamed: 2 ABCarmichaelOmega solutions, 2026-12-25);
#                                  (2) every other top-level named declaration is made `private` (Lean mangles private
#                                      names by module, so helpers of two solutions cannot collide on import);
#                                  (3) a later `#print axioms solution` names the new constant, and a later
#                                      `export <ns> (solution)` becomes a comment (6 solutions, counted in
#                                      `edits.solution_refs_rewritten`);
#                                  nothing else is changed. `alias` declarations count as named declarations in (2).
#                                  Global `@[simp]`/`attribute [simp]`, instances and syntax commands of a solution
#                                  do reach the modules that import it here, whereas on the platform a solution is
#                                  compiled alone; they are counted (`edits` in
#                                  provenance.json) as the places where a full build could behave differently.
#   Theorems/Thm_<slug>.lean     the platform's own module for <name>: its preamble and its formal_statement,
#                                byte for byte, with two import lines added to the header and the single `sorry`
#                                replaced by `p2m_close @P2MRelease.sol_<slug>`. Downstream imports resolve unchanged.
#   Check.lean                   imports every root (goals, milestones, other items) and runs `#print axioms`.
#   Statements/Paper1.lean       Mathlib-only standalone statements of the roots (definitions inlined, `sorry` bodies).
#   provenance.json              per theorem: id, name, author, dates, visibility, chosen submission and its author.
# Why two modules per theorem and not one: the published statement is kept verbatim (it is the platform's stub with
# the proof filled in), and a solution's private copy of a preamble definition cannot clash with the preamble's own.
import sys, json, os, re, hashlib, shutil

EXP, PRJ = sys.argv[1], sys.argv[2]
DERIV = sys.argv[sys.argv.index("--derivation") + 1] if "--derivation" in sys.argv else "derivation.json"
VENDOR_ONLY = "--vendor-only" in sys.argv
D = json.load(open(EXP + "/" + DERIV))
THM = {}
for l in open(EXP + "/theorems.jsonl"):
    r = json.loads(l); THM[r["tid"]] = r
DEF = {}
for l in open(EXP + "/definitions.jsonl"):
    r = json.loads(l); DEF[r["slug"]] = r
choice = {t: c for t, c in D["choice"].items() if c}
# only the definition bundles the chosen closure uses (the export may hold bundles of other derivations)
USED_DEFS = set(D["definitions"])
C = sorted(D["choice"].keys(), key=lambda t: THM[t]["row"]["theorem_name"] if t in THM else t)
slug = lambda n: n.replace(".", "_")

IMP = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+")
def split_header(text):
    """(header_lines, body_lines): header = leading comments, blank lines and import lines."""
    lines = text.split("\n"); i, inblock, last_imp = 0, 0, -1
    for i, line in enumerate(lines):
        s = line.strip()
        if inblock:
            inblock += s.count("/-") - s.count("-/"); continue
        if not s or s.startswith("--"): continue
        if s.startswith("/-") and not s.startswith("/--"):
            inblock = s.count("/-") - s.count("-/"); continue
        if IMP.match(line): last_imp = i; continue
        break
    return lines[:last_imp + 1], lines[last_imp + 1:]

DECL_KW = r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)"
DECL = re.compile(r"^(?P<ind>\s*)(?P<pre>(?:(?:open\s[^\n]*?\sin|set_option\s+\S+\s+\S+\s+in)\s+)*)"
                  r"(?P<attr>(?:@\[[^\]]*\]\s*)*)(?P<vis>(?:private|protected)\s+)?"
                  r"(?P<mods>(?:noncomputable\s+)?(?:unsafe\s+)?(?:partial\s+|nonrec\s+)?)(?P<kw>" + DECL_KW + r")\b(?P<rest>.*)$")
SOLN = re.compile(r"^(?P<head>\s*(?:@\[[^\]]*\]\s*)*(?:theorem|lemma)\s+)(?:_root_\.)?solution(?P<tail>(?=[\s(:{\[.]|$).*)$")
SYN = re.compile(r"^(?P<attr>(?:@\[[^\]]*\]\s*)*)(?P<kw>notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules)\b")

def localize_simp(attr):
    # `simp` as an attribute item (not `local simp`, `scoped simp`, `-simp`, `simp_*`)
    return re.sub(r"(?<![\w\-])(?<!local )(?<!scoped )simp(?![\w])", "local simp", attr)

def strip_comments_mask(lines):
    """For each line, True if it starts inside a block comment or string-free region we should not edit."""
    mask, depth = [], 0
    for line in lines:
        mask.append(depth > 0)
        depth += line.count("/-") - line.count("-/")
        depth = max(depth, 0)
    return mask

def namespace_stack(lines, incomment):
    """For each line, the `namespace` names open at its start (sections are tracked so that their `end` pops them)."""
    st, out = [], []
    for line, inc in zip(lines, incomment):
        out.append([n for k, n in st if k == "ns"])
        if inc: continue
        m = re.match(r"^\s*(namespace|section)\b\s*(\S*)", line)
        if m: st.append(("ns" if m.group(1) == "namespace" else "sec", m.group(2))); continue
        m = re.match(r"^\s*end\b\s*(\S*)\s*$", line.split("--")[0])
        if m and st: st.pop()
    return out

def transform_solution(text, s):
    head, body = split_header(text)
    out, nsol, npriv, nsimp, nsyn = [], 0, 0, 0, 0
    incomment = strip_comments_mask(body)
    # Two accepted ABCarmichaelOmega solutions (p212b_gaussian, p212b_one_factor, 2026-12-25) declare a helper
    # `theorem solution` inside their own namespace and then the platform's `theorem solution` at the root, which calls
    # `<Ns>.solution`. Only when a text has more than one `theorem solution` line, and exactly one of them is at the
    # root: the root one is the solution (renamed as below); the namespaced ones are ordinary declarations (made
    # private by edit (2)), and the references `<Ns>.solution` to them are left as they are. Texts with a single
    # `theorem solution` line (every solution of the earlier exports) are handled exactly as before.
    keep, kept_lines = set(), set()   # namespaces whose `solution` is an ordinary declaration, and its lines
    sol_lines = [k for k, (line, inc) in enumerate(zip(body, incomment)) if not inc and SOLN.match(line)]
    if len(sol_lines) > 1:
        nss = namespace_stack(body, incomment)
        root = [k for k in sol_lines if not nss[k]]
        if len(root) == 1:
            for k in sol_lines:
                if k not in root: keep.add(".".join(nss[k])); kept_lines.add(k)
            sol_lines = root
    for k, (line, inc) in enumerate(zip(body, incomment)):
        if inc:
            out.append(line); continue
        m = SOLN.match(line) if (not keep or k in sol_lines) else None
        if m:
            nsol += 1
            out.append(m.group("head") + "_root_.P2MRelease.sol_" + s + m.group("tail")); continue
        m = DECL.match(line)
        if m and not (m.group("kw") == "instance" and re.search(r"\b(local|scoped)\s+$", m.group("mods") or "")):
            npriv += 1
            if "simp" in m.group("attr") and "local simp" not in m.group("attr"): nsimp += 1
            out.append(m.group("ind") + m.group("pre") + m.group("attr") + "private " + m.group("mods") + m.group("kw")
                       + m.group("rest"))
            continue
        ma = re.match(r"^(\s*)attribute\s*\[([^\]]*)\]", line)
        if ma and re.search(r"(?<![\w\-])(?<!local )(?<!scoped )simp\b", ma.group(2)): nsimp += 1
        if SYN.match(line): nsyn += 1
        out.append(line)
    # References to the renamed `solution` after its declaration (found in 6 accepted solutions, 2026-12-23):
    # `#print axioms solution` names the new constant; `export <ns> (solution)`, which put a namespaced `solution` at
    # the root for the platform, is turned into a comment (the theorem is already `_root_.P2MRelease.sol_<slug>`).
    nref, incomment = 0, strip_comments_mask(out)
    for k, (line, inc) in enumerate(zip(out, incomment)):
        if inc: continue
        m = re.match(r"^(\s*#(?:print\s+axioms|print|check)\s+)(?:[\w.]*\.)?solution(?![\w'])(.*)$", line)
        if m:
            out[k] = m.group(1) + "P2MRelease.sol_" + s + m.group(2); nref += 1; continue
        m = re.match(r"^\s*export\s+\S+\s+\(\s*solution\s*\)\s*$", line)
        if m:
            out[k] = f"-- generate_lake.py: export removed, the solution is P2MRelease.sol_{s}: " + line.strip(); nref += 1
            continue
        refs = re.findall(r"(?<![\w'])((?:[\w.]*\.)?)solution(?![\w'!?])", line.split("--")[0])
        refs = [r for r in refs if r[:-1] not in keep]   # `<Ns>.solution`, an ordinary declaration (see above)
        if refs and not SOLN.match(line) and "P2MRelease.sol_" not in line and k not in kept_lines:
            nref += 1000                                   # an unhandled reference: reported as a problem
    return "\n".join(head + out), dict(solution_renamed=nsol, privatized=npriv, global_simp_attrs=nsimp,
                                        global_syntax_cmds=nsyn, solution_refs_rewritten=nref)

SORRY = re.compile(r"\bsorry\b")
def theorem_module(row, s):
    pre = row.get("preamble") or ""
    fs = row["formal_statement"]
    hits = list(SORRY.finditer(fs))
    if len(hits) != 1: return None, f"{len(hits)} sorry tokens in formal_statement"
    h = hits[0]
    before = fs[:h.start()]
    proof = f"p2m_close @P2MRelease.sol_{s}"
    if not re.search(r"\bby\s*$", before): proof = f"(by {proof})"
    fs2 = before + proof + fs[h.end():]
    hd, bd = split_header(pre)
    extra = ["import P2MRelease.Close", f"import Proofs.Sol_{s}"]
    text = "\n".join(hd + extra + bd) + "\n\n" + fs2 + ("\n" if not fs2.endswith("\n") else "")
    return text, None

def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w").write(text)

CLOSE = r'''import Lean
/-!
`p2m_close e` closes a goal stated with binders before the colon by reverting every local hypothesis and then
`exact e`. It is used in `Theorems/Thm_*.lean` to prove a platform statement, kept verbatim, from the accepted
solution, whose type is the same `∀`-statement. Meta code only: it adds no axiom.
-/
open Lean Elab Tactic Meta

elab "p2m_close " e:term : tactic => withMainContext do
  let lctx ← getLCtx
  let fvs := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g) ← (← getMainGoal).revert fvs (preserveOrder := true)
  replaceMainGoal [g]
  withMainContext do
    evalTactic (← `(tactic| exact $e))

example (n : Nat) (_h : 0 < n) : 0 < n + 1 := by
  p2m_close @(fun (m : Nat) (_ : 0 < m) => Nat.succ_pos m)
'''

def main():
    if os.path.exists(PRJ):
        for sub in ("Definitions", "Proofs", "Theorems", "P2MRelease", "Statements"):
            shutil.rmtree(os.path.join(PRJ, sub), ignore_errors=True)
    os.makedirs(PRJ, exist_ok=True)
    if not VENDOR_ONLY: write_project_files()
    write(PRJ + "/P2MRelease/Close.lean", CLOSE)
    stats, prov, problems = {}, [], []
    for d, r in sorted(DEF.items()):
        if d not in USED_DEFS: continue
        if r["row"]: write(f"{PRJ}/Definitions/Def_{d}.lean", r["row"]["definition"].rstrip("\n") + "\n")
        else: problems.append(("definition", d, r["error"]))
    generate_closure(prov, problems)
    renames = apply_renames(problems)
    if not VENDOR_ONLY: write_check_and_statements()
    json.dump(prov, open(PRJ + "/provenance.json", "w"), indent=1)
    json.dump({"problems": problems, "renames": renames}, open(PRJ + "/generate_report.json", "w"), indent=1)
    print("theorems", len(prov), "definitions", sum(1 for d in USED_DEFS if d in DEF and DEF[d]["row"]),
          "problems", len(problems))
    for p in problems[:30]: print(" ", p)

# ---------------------------------------------------------------------------------------------------------------
# Documented renames (owner's decision of 2026-12-23). Two pairs of vendored modules declare the same public
# constant, and Lean refuses to import two modules that do. In each pair the two declarations have the same
# statement, so either copy serves; the copy inside a definition bundle is renamed by a `_vendored_<module>`
# suffix, and every reference to it in a module that sees that bundle (on the platform: through its Definitions
# imports and the statement stubs it imports) is renamed with it. Comments and strings are left alone. Published
# theorem statements (Theorems/Thm_*) are never touched; the generator stops if a rename would reach one, or if a
# module that mentions the name sees both declarations. Written to CHANGES-FROM-PROVE2ME.md and generate_report.json.
RENAMES = [
    dict(module="Definitions.Def_SWPort_000", bundle="SWPort_000",
         old="AnalyticOn.norm_le_of_norm_le_on_sphere", full="AnalyticOn.norm_le_of_norm_le_on_sphere",
         other="Theorems.Thm_AnalyticOn_norm_le_of_norm_le_on_sphere",
         other_desc="the platform theorem `AnalyticOn.norm_le_of_norm_le_on_sphere` (theorem {tid}), vendored as "
                    "its own module (the bundle's own comment cites theorem f4367304-79cd-42e1-af9f-c03d30787391, "
                    "an id this export does not hold)",
         reason="the bundle inlines its own copy (declared `_root_.`) of the platform theorem, with the same "
                "statement; the two first meet in `Proofs.Sol_NearCubicPrimality_uniform_character_ramp_count`"),
]
for _n in ("zeta_three_halves_eq", "zeta_three_halves_nonneg", "rpow_three_halves"):
    RENAMES.append(dict(module="Definitions.Def_TGRZ_TG17b_Zeta3", bundle="TGRZ_TG17b_Zeta3",
                        old=_n, full="TernaryGoldbach.MinorArcs." + _n,
                        other="Definitions.Def_V2T8_S1Lemma",
                        other_desc="the definition bundle `V2T8_S1Lemma` (definition "
                                   "654067d0-a964-5e48-b4a2-49d041244ca1), which declares the same name with the "
                                   "same statement and proof text",
                        reason="both bundles declare it; the bundle `V2T33_TIIDefs2` imports both (through "
                               "`V2T9_T2Defs`), so the pair may already clash on the platform itself"))

def code_spans(text):
    """[(start, end)] of the parts of `text` outside comments and string literals."""
    spans, i, n, depth, start = [], 0, len(text), 0, 0
    while i < n:
        if depth == 0 and text.startswith('"', i):
            spans.append((start, i)); j = i + 1
            while j < n and text[j] != '"': j += 2 if text[j] == "\\" else 1
            i = start = j + 1; continue
        if text.startswith("/-", i):
            if depth == 0: spans.append((start, i))
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2
            if depth == 0: start = i
            continue
        if depth == 0 and text.startswith("--", i):
            spans.append((start, i)); j = text.find("\n", i); i = start = (n if j < 0 else j); continue
        i += 1
    if depth == 0: spans.append((start, n))
    return [(a, b) for a, b in spans if b > a]

def rename_in(text, old, new):
    pat = re.compile(r"(?<![\w'])" + re.escape(old) + r"(?![\w'!?])")
    out, last, k = [], 0, 0
    for a, b in code_spans(text):
        out.append(text[last:a]); seg = text[a:b]
        seg, c = pat.subn(new, seg); k += c
        out.append(seg); last = b
    out.append(text[last:]); return "".join(out), k

def module_imports(text):
    hd, _ = split_header(text)
    return [w for l in hd if IMP.match(l) for w in IMP.sub("", l).split()]

def apply_renames(problems):
    files = {}
    for sub in ("Definitions", "Proofs", "Theorems"):
        d = os.path.join(PRJ, sub)
        if not os.path.isdir(d): continue
        for f in os.listdir(d):
            if f.endswith(".lean"): files[f"{sub}.{f[:-5]}"] = os.path.join(d, f)
    text = {m: open(p).read() for m, p in files.items()}
    imps = {m: [i for i in module_imports(t) if i in files] for m, t in text.items()}
    memo = {}
    def visible(m):
        # what the module sees on the platform: its imports, without the two edges the generator adds to Thm_* modules
        # (P2MRelease.Close and Proofs.Sol_*), transitively; a solution sees the statements it imports, not their proofs
        if m in memo: return memo[m]
        memo[m] = set(); r = set()
        for i in imps[m]:
            if i.startswith("Proofs.") and m.startswith("Theorems."): continue
            r |= {i} | visible(i)
        memo[m] = r; return r
    done = []
    for rn in RENAMES:
        A, B = rn["module"], rn["other"]
        if A not in files: continue                      # the bundle is not in this closure
        new = rn["old"] + "_vendored_" + A.split(".")[-1]
        pat = re.compile(r"(?<![\w'])" + re.escape(rn["old"]) + r"(?![\w'!?])")
        targets = []
        for m in sorted(files):
            if m != A and A not in visible(m): continue
            if not any(pat.search(text[m][a:b]) for a, b in code_spans(text[m])): continue
            if m.startswith("Theorems."):
                raise SystemExit(f"rename of {rn['old']} would edit the published statement module {m}")
            if m != A and (m == B or B in visible(m)):
                raise SystemExit(f"{m} mentions {rn['old']} and sees both {A} and {B}")
            targets.append(m)
        if A not in targets: raise SystemExit(f"{A} does not declare {rn['old']} where expected")
        refs = []
        for m in targets:
            before = text[m]
            text[m], k = rename_in(before, rn["old"], new)
            diffs = [(i + 1, a.strip(), b.strip()) for i, (a, b) in
                     enumerate(zip(before.split("\n"), text[m].split("\n"))) if a != b]
            refs.append(dict(module=m, occurrences=k, lines=[x[0] for x in diffs]))
            open(files[m], "w").write(text[m])
        did = DEF[rn["bundle"]]["row"]["definition_id"]
        tid = next((t for t in C if t in THM and B == "Theorems.Thm_" + slug(THM[t]["row"]["theorem_name"])), "?")
        done.append(dict(module=A, bundle=rn["bundle"], definition_id=did,
                         author=DEF[rn["bundle"]]["row"].get("created_by_username"),
                         original=rn["full"], new=rn["full"][:-len(rn["old"])] + new, other=B,
                         other_desc=rn["other_desc"].format(tid=tid), reason=rn["reason"], edited=refs))
    if done: write_changes(done)
    return done

def write_changes(done):
    L = ["# Changes from Prove2Me in the vendored closure", "",
         "Generated by `tools/generate_lake.py` (the `RENAMES` table there). The owner decided on 2026-12-23 that the",
         "two duplicate-name pairs of the vendored closure may be fixed by a documented rename in these vendored copies",
         "only. Nothing on Prove2Me is changed.", "",
         "Lean refuses to import two modules that declare the same constant. In each pair below the two declarations",
         "have the same statement, so either copy serves. The copy inside a definition bundle is renamed with a",
         "`_vendored_<module>` suffix, and so is every reference to it in a module that sees that bundle. Comments and",
         "strings are left alone. No published theorem statement (`Theorems/Thm_*.lean`) is changed by these renames",
         "(the generator refuses to). The edited files are listed below: "
         + ("all are definition bundles; no accepted solution (`Proofs/Sol_*.lean`) is edited."
            if all(e["module"].startswith("Definitions.") for d in done for e in d["edited"])
            else "they include accepted solutions (`Proofs/Sol_*.lean`)."),
         "", "## Renames", "",
         "| Module | Original name | New name | Prove2Me id (bundle, author) | Clashes with | Reason |",
         "|---|---|---|---|---|---|"]
    for d in done:
        L.append(f"| `{d['module']}` | `{d['original']}` | `{d['new']}` | definition `{d['definition_id']}` "
                 f"(`{d['bundle']}`, by {d['author']}) | `{d['other']}`: {d['other_desc']} | {d['reason']} |")
    L += ["", "## Files edited", "",
          "Each edit replaces the original name by the new one on the lines listed (line numbers of the vendored file);",
          "nothing else in the file changes.", "", "| File | Name | Occurrences | Lines |", "|---|---|---|---|"]
    for d in done:
        for e in d["edited"]:
            f = "lean/vendor/" + e["module"].replace(".", "/") + ".lean"
            L.append(f"| `{f}` | `{d['original'].split('.')[-1]}` | {e['occurrences']} | "
                     + ", ".join(map(str, e["lines"])) + " |")
    L += ["", "## Note on the second pair", "",
          "The bundle `V2T33_TIIDefs2` (definition `634cd1ef-f620-5561-9cbc-85d4d6fc43aa`, 2026-12-12) imports",
          "`TGRZ_TG17b_Zeta3` directly and `V2T8_S1Lemma` through `V2T9_T2Defs`, and both declare the three names",
          "above. So, as the bundles read on Prove2Me today, the pair may already clash on the platform itself. Possibly",
          "one of the bundles was edited after `V2T33_TIIDefs2` was accepted. This was not checked on the platform.", ""]
    write(PRJ + "/CHANGES-FROM-PROVE2ME.md", "\n".join(L))

def write_project_files():
    write(PRJ + "/lean-toolchain", "leanprover/lean4:v4.33.1\n")
    write(PRJ + "/lakefile.lean", '''import Lake
open Lake DSL

package «paper1_release» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

lean_lib «P2MRelease» where
lean_lib «Definitions» where
lean_lib «Proofs» where
lean_lib «Theorems» where
lean_lib «Statements» where
@[default_target]
lean_lib «Check» where
''')
    man = json.load(open(os.path.expanduser((os.environ.get("P2M_WORKSPACE") or sys.exit("set P2M_WORKSPACE to a Lake workspace pinned to Mathlib 0df444a")) + "/lake-manifest.json")))
    man["name"] = "paper1_release"
    write(PRJ + "/lake-manifest.json", json.dumps(man, indent=1) + "\n")

def generate_closure(prov, problems):
    for t in C:
        if t not in THM or t not in choice:
            problems.append(("theorem", t, "not exported or ungrounded")); continue
        row = THM[t]["row"]; nm = row["theorem_name"]; s = slug(nm); sid = choice[t]["sid"]
        sol = open(f"{EXP}/solutions/{sid}.lean").read()
        st, info = transform_solution(sol, s)
        if info["solution_renamed"] != 1: problems.append(("solution", nm, f"{info['solution_renamed']} `theorem solution` lines"))
        if info["solution_refs_rewritten"] >= 1000: problems.append(("solution", nm, "unhandled reference to `solution`"))
        write(f"{PRJ}/Proofs/Sol_{s}.lean", st.rstrip("\n") + "\n")
        tm, err = theorem_module(row, s)
        if err: problems.append(("statement", nm, err)); continue
        write(f"{PRJ}/Theorems/Thm_{s}.lean", tm)
        acc = next(a for a in THM[t]["accepted"] if a["id"] == sid)
        prov.append(dict(theorem_id=t, name=nm, created_by=row.get("created_by_username"), created_at=row.get("created_at"),
                         visibility=row.get("visibility"), mathlib_rev=row.get("mathlib_rev"), status=row.get("status"),
                         submission_id=sid, submission_author=acc.get("username"), submitted_at=acc.get("created_at"),
                         accepted_at=acc.get("accepted_at"), rank=D["rank"].get(t), deps=choice[t]["deps"], edits=info))

def write_check_and_statements():
    roots = [(n, t) for n, t in D["roots"]]
    chk = ["import " + f"Theorems.Thm_{slug(n)}" for n, _ in roots] + [""]
    chk += [f"#print axioms {n}" for n, _ in roots]
    write(PRJ + "/Check.lean", "\n".join(chk) + "\n")
    # standalone statements, Mathlib only
    defs_needed, seen = [], set()
    def adddef(d):
        if d in seen or d not in DEF or not DEF[d]["row"]: return
        seen.add(d)
        hd, _ = split_header(DEF[d]["row"]["definition"])
        for l in hd:
            for m in re.findall(r"Definitions\.Def_(\S+)", l): adddef(m)
        defs_needed.append(d)
    blocks, mimports, nonmathlib = [], set(), []
    rows = [THM[t]["row"] for _, t in roots]
    for row in rows:
        hd, _ = split_header(row.get("preamble") or "")
        for l in hd:
            for m in re.findall(r"Definitions\.Def_(\S+)", l): adddef(m)
    def mathlib_part(text, who):
        hd, bd = split_header(text)
        for l in hd:
            if IMP.match(l):
                for mod in l.split()[1:]:
                    if mod.startswith("Mathlib") or mod in ("Lean", "Batteries"): mimports.add(mod)
                    elif not mod.startswith("Definitions."): nonmathlib.append((who, mod))
        return "\n".join(bd).strip("\n")
    for d in defs_needed:
        blocks.append(f"-- Definition bundle Def_{d} (platform definition `{DEF[d]['row']['definition_name']}`, "
                      f"id {DEF[d]['row']['definition_id']})\n" + mathlib_part(DEF[d]["row"]["definition"], d))
    for row in rows:
        b = mathlib_part(row.get("preamble") or "", row["theorem_name"])
        blocks.append(f"-- {row['theorem_name']} (theorem id {row['theorem_id']})\nsection\n" + (b + "\n" if b else "")
                      + row["formal_statement"].strip("\n") + "\nend")
    hdr = ["/-!", "Standalone statements of the Prove2Me items of paper 1 (mission 30385f4b), generated by",
           "`generate_lake.py`. Imports Mathlib only; the platform definition bundles are inlined. Every body is `sorry`:",
           "this file states, it does not prove. The proofs are `Theorems/Thm_*.lean` (see `Check.lean`).", "-/"]
    write(PRJ + "/Statements/Paper1.lean", "\n".join(["import " + m for m in sorted(mimports)] + hdr) + "\n\n"
          + "\n\n".join(blocks) + "\n")
    if nonmathlib: print("statements file non-Mathlib imports", nonmathlib[:5])

main()
