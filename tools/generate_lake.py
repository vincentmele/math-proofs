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
#                                below; author's decisions of 2026-12-23 and 2026-12-27) that remove the duplicate-name pairs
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
# Attribution headers (2026-12-27, the author's word: "with proper attribution in the files themselves"): every file
# under Definitions/, Proofs/ and Theorems/ begins with a block comment (HEADER_START ... "-/" on a line of its own),
# placed before the file's first line, that names the Prove2Me item (name, id, link), the statement's or bundle's
# author and date, the accepted submission used (id, author, dates), the licence that Prove2Me's terms give it, and
# the mechanical edits of that file. Nothing else in a file changes because of it; check_structure.py removes it
# before comparing a statement with the published one. Rename line numbers in CHANGES-FROM-PROVE2ME.md count it.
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
    # Recursive references (2026-12-27, three solutions of the mission-240 closure prove `theorem solution` by
    # structural recursion and call `solution` in its own body): inside the renamed declaration, up to the next
    # top-level command, a bare `solution` is the declaration itself and becomes `P2MRelease.sol_<slug>`.
    nrec, inc2 = 0, strip_comments_mask(out)
    TOPCMD = re.compile(r"^(?:theorem|lemma|def|abbrev|instance|example|structure|class|inductive|opaque|alias|end|"
                        r"namespace|section|open|set_option|variable|universe|attribute|noncomputable|private|"
                        r"protected|@\[|#|/--|/-!|macro|syntax|notation|elab|mutual)\b")
    for k0, line in enumerate(out):
        if inc2[k0] or "_root_.P2MRelease.sol_" + s not in line or not re.match(r"^\s*(?:@\[[^\]]*\]\s*)*(?:theorem|lemma)\s", line):
            continue
        for k in range(k0 + 1, len(out)):
            if not inc2[k] and TOPCMD.match(out[k]): break
            if inc2[k]: continue
            code, sep, cmt = out[k].partition("--")
            new_code, c = re.subn(r"(?<![\w'.])solution(?![\w'!?])", "P2MRelease.sol_" + s, code)
            if c: out[k] = new_code + sep + cmt; nrec += c
        break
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
        # `<Ns>.solution`, an ordinary declaration (see above); also `<Ns>.solution` written relative to an open
        # enclosing namespace (`TaoFivePrimes.solution` for `Prove2MeGammaLower.TaoFivePrimes.solution`, 2026-12-27)
        refs = [r for r in refs if not any(q == r[:-1] or q.endswith("." + r[:-1]) for q in keep if r[:-1])]
        if refs and not SOLN.match(line) and "P2MRelease.sol_" not in line and k not in kept_lines:
            nref += 1000                                   # an unhandled reference: reported as a problem
    info = dict(solution_renamed=nsol, privatized=npriv, global_simp_attrs=nsimp, global_syntax_cmds=nsyn,
                solution_refs_rewritten=nref)
    if nrec: info["recursive_refs_rewritten"] = nrec
    return "\n".join(head + out), info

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

# ---------------------------------------------------------------------------------------------------------------
# Attribution headers (2026-12-27). Prove2Me's terms put public contributions under Apache-2.0 from LICENCE_CUT; an
# item dated earlier (a statement or bundle created, or a proof submitted or accepted, before then) is marked
# "licence not confirmed; see NOTICE", as NOTICE marks it [pre-2026-09-24] (the author's word of 2026-12-25: "Publish
# with NOTICE"). The header of a file judges the dates of that file's own content: a statement module the statement's
# date, a solution module the dates of its submission, a bundle its creation date.
HEADER_START = "/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs."
LICENCE_CUT = "2026-09-24T15:55:00"
LINK_T = "https://prove2.me/theorems/{}"
def _when(d): return (d[:10] + " " + d[11:16] + " UTC") if d else "date not recorded"
def _early(*ds): return [d for d in ds if d and d[:19] < LICENCE_CUT]
def _clean(x): return (str(x) if x else "not recorded").replace("/-", "/ -").replace("-/", "- /")
def _licence(what, *ds):
    e = _early(*ds)
    if e:
        return [f"Licence: not confirmed; see NOTICE. This {what} is dated {_when(min(e))}, before 2026-09-24 15:55 UTC,",
                "  from when Prove2Me's terms put public contributions under the Apache License 2.0."]
    return [f"Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.",
            f"  (This {what} is dated {_when(max(d for d in ds if d) if any(ds) else None)}.)"]
def header_block(lines):
    return "\n".join([HEADER_START] + lines + ["-/"]) + "\n"
def strip_header(text):
    """The file without its attribution header (inverse of add_headers; used by check_structure.py)."""
    if not text.startswith(HEADER_START): return text
    end = text.find("\n-/\n")
    return text[end + 4:] if end >= 0 else text

def theorem_header(pr):
    return header_block([
        f"Theorem `{pr['name']}`, Prove2Me theorem {pr['theorem_id']}",
        f"  {LINK_T.format(pr['theorem_id'])}",
        f"Statement by {_clean(pr['created_by'])}, published {_when(pr['created_at'])}.",
        f"Proof used: accepted submission {pr['submission_id']} by {_clean(pr['submission_author'])},",
        f"  submitted {_when(pr['submitted_at'])}, accepted {_when(pr['accepted_at'])};",
        f"  its module is `vendor/Proofs/Sol_{slug(pr['name'])}.lean`.",
        *_licence("statement", pr["created_at"]),
        "Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the",
        f"  single `sorry` replaced by `p2m_close @P2MRelease.sol_{slug(pr['name'])}`. Otherwise the published",
        "  preamble and formal statement, byte for byte."])

def solution_header(pr):
    e = pr["edits"]; n = e.get("privatized", 0); r = e.get("solution_refs_rewritten", 0)
    edits = ["Mechanical edits: this comment; `theorem solution` renamed",
             f"  `_root_.P2MRelease.sol_{slug(pr['name'])}`;",
             f"  {n} other top-level named declaration{'' if n == 1 else 's'} made `private`"
             + (f"; {r} later reference{'' if r == 1 else 's'} to `solution` rewritten" if r else "")
             + (f"; {e['recursive_refs_rewritten']} recursive call{'' if e['recursive_refs_rewritten'] == 1 else 's'}"
                f" to `solution` in its own proof renamed with it" if e.get("recursive_refs_rewritten") else "")
             + (";" if e.get("line_ends_normalized") else ". Otherwise the accepted text, byte for byte.")]
    if e.get("line_ends_normalized"):
        edits += ["  its CR LF line ends written as LF. Otherwise the accepted text, byte for byte."]
    return header_block([
        f"Accepted proof of theorem `{pr['name']}`, Prove2Me theorem {pr['theorem_id']}",
        f"  {LINK_T.format(pr['theorem_id'])}",
        f"Submission {pr['submission_id']} by {_clean(pr['submission_author'])},",
        f"  submitted {_when(pr['submitted_at'])}, accepted {_when(pr['accepted_at'])}.",
        f"Statement by {_clean(pr['created_by'])}, published {_when(pr['created_at'])}.",
        *_licence("proof", pr["submitted_at"], pr["accepted_at"]),
        *edits])

def definition_header(row, renamed):
    did = row["definition_id"]
    lines = [f"Definition bundle `{row['definition_name']}`, Prove2Me definition {did}",
             f"  https://prove2.me/api/v1/definitions/{did}",
             "  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)",
             f"By {_clean(row.get('created_by_username'))}, published {_when(row.get('created_at'))}.",
             *_licence("bundle", row.get("created_at"))]
    if renamed:
        lines += ["Mechanical edits: this comment, and the renames of " + ", ".join(f"`{x}`" for x in renamed)
                  + " listed in", "  `lean/vendor/CHANGES-FROM-PROVE2ME.md`. Otherwise the bundle, byte for byte."]
    else:
        lines += ["Mechanical edits: this comment only. Otherwise the bundle, byte for byte."]
    return header_block(lines)

def add_headers(prov, renames):
    """Prepend the attribution header to every vendored file; shift the rename line numbers by its length."""
    renamed = {}
    for d in renames:
        for e in d["edited"]:
            if e["occurrences"]: renamed.setdefault(e["module"], []).append(d["original"].split(".")[-1])
    shift = {}
    def put(path, mod, hdr):
        t = open(path).read()
        if t.startswith(HEADER_START): raise SystemExit(f"{path} already has a header")
        open(path, "w").write(hdr + t); shift[mod] = hdr.count("\n")
    for pr in prov:
        s_ = slug(pr["name"])
        put(f"{PRJ}/Theorems/Thm_{s_}.lean", f"Theorems.Thm_{s_}", theorem_header(pr))
        put(f"{PRJ}/Proofs/Sol_{s_}.lean", f"Proofs.Sol_{s_}", solution_header(pr))
    for d, r in sorted(DEF.items()):
        if d not in USED_DEFS or not r["row"]: continue
        m = f"Definitions.Def_{d}"
        put(f"{PRJ}/Definitions/Def_{d}.lean", m, definition_header(r["row"], renamed.get(m, [])))
    for d in renames:
        for e in d["edited"]:
            e["lines"] = [k + shift.get(e["module"], 0) for k in e["lines"]]
    return len(shift)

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
    nhdr = add_headers(prov, renames)
    write_changes(renames, nhdr, len(prov), sum(1 for p in prov if p["edits"].get("line_ends_normalized")))
    if not VENDOR_ONLY: write_check_and_statements()
    json.dump(prov, open(PRJ + "/provenance.json", "w"), indent=1)
    json.dump({"problems": problems, "renames": renames}, open(PRJ + "/generate_report.json", "w"), indent=1)
    print("theorems", len(prov), "definitions", sum(1 for d in USED_DEFS if d in DEF and DEF[d]["row"]),
          "problems", len(problems))
    for p in problems[:30]: print(" ", p)

# ---------------------------------------------------------------------------------------------------------------
# Documented renames (author's decision of 2026-12-23; pairs three to seven on 2026-12-30). Pairs of vendored modules declare the same public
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
# Third pair (2026-12-30, the mission on Larsen's method; the author's "Rename duplicates" of 2026-12-27): both
# PrimeNumberTheoremAnd ports declare the lemma `Finset.Ioc_eq_Ico`. The lemmas are theorems of the same type, which
# Lean accepts twice on import, but their auxiliary matchers are definitions, which it does not. The TPB copy is the
# one renamed: of the two bundles it has fewer dependants (12 modules see it on the platform, 28 import it here,
# against 30 and 82), and in either bundle the rename touches only the bundle itself (2 occurrences).
RENAMES.append(dict(module="Definitions.Def_TPB_PrimeNumberTheoremAnd_ZetaBounds", bundle="TPB_PrimeNumberTheoremAnd_ZetaBounds",
                    old="Finset.Ioc_eq_Ico", full="Finset.Ioc_eq_Ico",
                    other="Definitions.Def_HughesCSP_LeanLabBV_PNTPort_StrongPNT_ZetaBounds",
                    other_desc="the definition bundle `HughesCSP_LeanLabBV_PNTPort_StrongPNT_ZetaBounds` (definition "
                               "4f225a4b-6218-5f70-8d70-33d291317d45), which declares the same lemma (as "
                               "`_root_.Finset.Ioc_eq_Ico`) with the same statement",
                    reason="both bundles declare it; the two lemmas have the same type, but their auxiliary matchers "
                           "`Finset.Ioc_eq_Ico.match_1_3` and `match_1_5` are definitions, which Lean does not accept twice "
                           "on import; the two bundles first meet in `Proofs.Sol_LarsenShiftedCarmichael_prop_5_5`, and "
                           "in `Check.lean`"))
# Pairs four to seven (2026-12-30, the same decision): four TPB_PrimeNumberTheoremAnd_* bundles and four
# Zeta23_FromPNTPlus_* bundles (two ports of the same PrimeNumberTheoremAnd files) define the same ten constants, with
# the same text. Definitions are never accepted twice on import; only Check.lean (which imports every item) sees both
# sides. The TPB copies are renamed: on that side the renames reach only TPB bundles, whereas on the Zeta23 side the
# ResidueCalcOnRectangles names reach a published statement, which the generator refuses.
for _b, _names, _zid in (
        ("EulerMaclaurin", ("B1",), "e61bbf74-9e4f-4778-9819-e2bc0f854389"),
        ("Rectangle", ("RectangleBorder",), "eecb5b52-3102-4960-8727-baa0c0253630"),
        ("ResidueCalcOnRectangles", ("HIntegral", "HolomorphicOn", "RectangleBorderIntegrable", "RectangleIntegral",
                                     "RectangleIntegral'", "VIntegral"), "8a9abcbc-cb2f-466c-a6dc-8858ca37dc65"),
        ("ZetaBounds", ("riemannZeta0", "ζ₀'"), "1f12b5e3-7845-44ed-a604-740cc4b5c9ba")):
    for _n in _names:
        RENAMES.append(dict(module="Definitions.Def_TPB_PrimeNumberTheoremAnd_" + _b, bundle="TPB_PrimeNumberTheoremAnd_" + _b,
                            old=_n, full=_n, other="Definitions.Def_Zeta23_FromPNTPlus_" + _b,
                            other_desc="the definition bundle `Zeta23_FromPNTPlus_" + _b + "` (definition " + _zid + "), which "
                                       "defines the same constant with the same text",
                            reason="both bundles define it; Lean does not accept a definition twice on import, and the two "
                                   "bundles meet in `Check.lean` (the TPB side through the items `prop_5_5`, "
                                   "`prop_5_5_sieve_counts`, `p246p_heart` and `p246p_lower`, the other through 64 earlier items)"))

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
    return done

def npairs(done):
    """Number of distinct (renamed module, clashing module) pairs among the renames."""
    return len({(d["module"], d["other"]) for d in done})

def write_changes(done, nhdr=0, nthm=0, ncrlf=0):
    L = ["# Changes from Prove2Me in the vendored closure", "",
         "Generated by `tools/generate_lake.py`. Nothing on Prove2Me is changed. Apart from the mechanical edits of the",
         "solutions and statement modules that the repository README describes (renaming `theorem solution`, making",
         "the other declarations of a solution `private`, the `sorry` of a statement module replaced by its proof),",
         "the vendored files differ from the platform's texts in two ways, both listed here: an attribution header in",
         f"every file, and the renames of {npairs(done)} duplicate-name pairs.", "",
         "## Attribution headers", "",
         f"Every vendored file ({nhdr} files: {nthm} statement modules `Theorems/Thm_*.lean`, {nthm} solution modules",
         f"`Proofs/Sol_*.lean` and {nhdr - 2 * nthm} definition bundles `Definitions/Def_*.lean`) begins with a block comment, added",
         "on 2026-12-27 at the author's word (\"with proper attribution in the files themselves\"). It starts with the line",
         "", "    " + HEADER_START, "",
         "and ends with a line `-/`, and it comes before the file's first line. It names the Prove2Me item (name, id and",
         "link), the author and date of the statement or bundle, the accepted submission used (id, author, submission and",
         "acceptance dates), the licence, and that file's mechanical edits. The licence line reads \"Apache License 2.0,",
         "under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC\" when the file's own content (the",
         "statement, the proof or the bundle) is dated at or after that time, and \"not confirmed; see NOTICE\" when it is",
         "dated before, as `NOTICE` marks those items `[pre-2026-09-24]` (for a theorem, if either its statement or its",
         "proof is). The comment changes no declaration: published statements stay byte for byte as published after it,",
         "which `tools/check_structure.py` checks (it removes the comment first), and the accepted proofs and bundles",
         "stay byte for byte as accepted apart from the edits named in their header.", "",
         f"Line ends: {ncrlf} accepted solution text{' of the closure uses' if ncrlf == 1 else 's of the closure use'} CR LF line ends on the platform; the",
         "generator has always read solutions as text, so their vendored copies end lines with LF. Their headers say so.",
         "Statements and bundles are written as the platform returns them.", "",
         "## Renames", "",
         "The author decided on 2026-12-23 that the two duplicate-name pairs of the vendored closure then known may be",
         "fixed by a documented rename in these vendored copies only, and on 2026-12-27 (\"Rename duplicates\") the same for",
         f"later ones; {npairs(done)} pairs are renamed here (the third to the seventh on 2026-12-30, for the mission on",
         "Larsen's method).", "",
         "Lean refuses to import two modules that declare the same constant. In each pair below the two declarations",
         "have the same statement, so either copy serves. The copy inside a definition bundle is renamed with a",
         "`_vendored_<module>` suffix, and so is every reference to it in a module that sees that bundle. Comments and",
         "strings are left alone. No published theorem statement (`Theorems/Thm_*.lean`) is changed by these renames",
         "(the generator refuses to). The edited files are listed below: "
         + ("all are definition bundles; no accepted solution (`Proofs/Sol_*.lean`) is edited."
            if all(e["module"].startswith("Definitions.") for d in done for e in d["edited"])
            else "they include accepted solutions (`Proofs/Sol_*.lean`)."),
         "", "| Module | Original name | New name | Prove2Me id (bundle, author) | Clashes with | Reason |",
         "|---|---|---|---|---|---|"]
    for d in done:
        L.append(f"| `{d['module']}` | `{d['original']}` | `{d['new']}` | definition `{d['definition_id']}` "
                 f"(`{d['bundle']}`, by {d['author']}) | `{d['other']}`: {d['other_desc']} | {d['reason']} |")
    L += ["", "## Files edited", "",
          "Each edit replaces the original name by the new one on the lines listed (line numbers of the vendored file,",
          "its attribution header included); nothing else in the file changes.", "",
          "| File | Name | Occurrences | Lines |", "|---|---|---|---|"]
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
        sol = open(f"{EXP}/solutions/{sid}.lean").read()   # text mode: CR LF and CR line ends become LF
        st, info = transform_solution(sol, s)
        info["line_ends_normalized"] = b"\r" in open(f"{EXP}/solutions/{sid}.lean", "rb").read()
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
