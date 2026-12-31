# Lay out the public release repository from the export, the generated closure and the classification.
#
# Usage: uv run python -I release_layout.py EXPORTDIR VENDORDIR CLASSIFICATION.json MISSION_ITEMS.json CLONE [SUFFIX]
#   SUFFIX (optional) selects derivation_release<SUFFIX>.json and derivation_full<SUFFIX>.json in EXPORTDIR
#   EXPORTDIR          export_closure.py output, holding derivation_release.json and derivation_full.json
#   VENDORDIR          generate_lake.py --vendor-only output for derivation_release.json (already checked)
#   CLASSIFICATION     classify.py output
#   MISSION_ITEMS      mission_items.json (items of both missions, from the proposals as read back by GET)
#   CLONE              the local clone of the public repository
#
# Writes (and overwrites) in CLONE:
#   lean/lean-toolchain, lean/lakefile.lean, lean/lake-manifest.json
#   lean/vendor/{Definitions,Proofs,Theorems,P2MRelease}/, lean/vendor/provenance.json   (copied from VENDORDIR)
#   lean/MathProofs/<Namespace>/<item>.lean   one thin module per self-standing mission item: imports the vendored
#                                              statement module and says where the statement and proof are
#   lean/MathProofs.lean, lean/Check.lean      every self-standing item; Check runs `#print axioms` on each
#   lean/Statements/<Namespace>.lean           Mathlib-only statements of every mission item of the paper (bundles
#                                              inlined, `sorry` bodies; it states, it does not prove)
#   prove2me/<slug>/{submitted,statements,definitions}/, manifest.json, README.md
#   papers/<paper>/FORMAL.md                   numbered statement -> Lean name -> repository path -> group
#   NOTICE                                     attribution for every vendored Prove2Me item
# A mission entry of MISSION_ITEMS with "layout": "lean-only" (the order-three mission, 2026-12-24, whose
# prove2me/<slug>/ directory was exported separately and whose paper has no FORMAL.md yet) gets its Lean files only
# (thin modules, Check.lean lines, Statements/<Namespace>.lean); its prove2me/<slug>/ and papers/<dir>/ are left as
# they are. A mission entry may also list "helpers" (private helper theorems, same fields as items; the Williams-variants
# mission, 2026-12-24): they are treated as items, so each self-standing helper gets a thin module, a Check.lean line
# and a Statements block, also when no self-standing item imports it.
# Statements and solutions are copied byte for byte (the vendored Theorems/Proofs modules carry only the generator's
# documented mechanical edits); definition bundles too, except the documented renames of generate_lake.py (RENAMES),
# listed in lean/vendor/CHANGES-FROM-PROVE2ME.md.
import sys, os, re, json, shutil, hashlib

EXP, VEN, CLS, MIT, CLONE = sys.argv[1:6]
SUF = sys.argv[6] if len(sys.argv) > 6 else ""
THM = {}
for l in open(EXP + "/theorems.jsonl"):
    r = json.loads(l); THM[r["tid"]] = r
DEF = {}
for l in open(EXP + "/definitions.jsonl"):
    r = json.loads(l)
    if r.get("row"): DEF[r["slug"]] = r
REL = json.load(open(EXP + f"/derivation_release{SUF}.json"))
FULL = json.load(open(EXP + f"/derivation_full{SUF}.json"))
CL = json.load(open(CLS))
MI = json.load(open(MIT))
GROUP = {r["theorem_id"]: r for rows in CL.values() for r in rows}
slug = lambda n: n.replace(".", "_")
name = lambda t: THM[t]["row"]["theorem_name"]
LINK_T = "https://prove2.me/theorems/{}"
PAPERS = {p["paper"]: dict(slug=p["slug"], dir=p["dir"]) for p in MI}   # from MISSION_ITEMS
NS_SLUG = {p["namespace"]: p["slug"] for p in MI}
GROUP_TEXT = {
    "grh-hypothesis": "GRH as hypothesis only",
    "unconditional": "unconditional",
    "grh-proof": "contains the platform's GRH proof (Prove2Me shortcut only)",
    "not-proved": "Open on Prove2Me (not proved; used by nothing)",
    "not-vendored": ("rests on a platform theorem whose closure is not vendored (no proof of GRH or ERH in it; "
                     "Prove2Me shortcut only)"),
}
SELF = ("grh-hypothesis", "unconditional")

def write(path, text, binary=False):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "wb" if binary else "w").write(text)

def stmt_module(row):
    """The platform's module for a theorem: preamble, a blank line, formal_statement (as the generator uses it)."""
    t = (row.get("preamble") or "") + "\n\n" + row["formal_statement"]
    return t if t.endswith("\n") else t + "\n"

IMP = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+")
def split_header(text):
    lines = text.split("\n"); inblock, last_imp = 0, -1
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

def closure_of(der, root):
    """Theorems in the closure of root under a derivation: chosen proofs, statement imports, definition imports."""
    ch = {t: c for t, c in der["choice"].items() if c}
    seen, st = set(), [root]
    while st:
        t = st.pop()
        if t in seen or t not in THM: continue
        seen.add(t)
        deps = list(ch[t]["deps"]) if t in ch else []
        deps += der.get("def_theorem_deps", {}).get(t, [])
        pre = (THM[t]["row"].get("preamble") or "") + "\n" + THM[t]["row"]["formal_statement"]
        for m in re.findall(r"Theorems\.Thm_(\S+)", pre):
            deps += [u for u in BYSLUG.get(m, [])]
        st += [d for d in deps if not d.startswith("?")]
    return seen
BYSLUG = {}
for t in THM: BYSLUG.setdefault(slug(name(t)), []).append(t)

def lean_dir():
    L = CLONE + "/lean"
    for sub in ("vendor", "MathProofs", "Statements"):
        shutil.rmtree(L + "/" + sub, ignore_errors=True)
    for sub in ("Definitions", "Proofs", "Theorems", "P2MRelease"):
        shutil.copytree(VEN + "/" + sub, L + "/vendor/" + sub)
    shutil.copy(VEN + "/provenance.json", L + "/vendor/provenance.json")
    if os.path.exists(VEN + "/CHANGES-FROM-PROVE2ME.md"):
        shutil.copy(VEN + "/CHANGES-FROM-PROVE2ME.md", L + "/vendor/CHANGES-FROM-PROVE2ME.md")
    write(L + "/lean-toolchain", "leanprover/lean4:v4.33.1\n")
    write(L + "/lakefile.lean", '''import Lake
open Lake DSL

-- Lean v4.33.1 (lean-toolchain), Mathlib 0df444a (the Prove2Me environment), autoImplicit off as on Prove2Me.
package «math_proofs» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

-- The vendored Prove2Me closure keeps the platform's module names (Theorems.Thm_*, Definitions.Def_*), so every
-- published statement imports its dependencies unchanged.
-- These libraries have no root file, so `globs` names their modules (`lake build Statements` builds every
-- Statements/*.lean file).
lean_lib «P2MRelease» where
  srcDir := "vendor"
  globs := #[.submodules `P2MRelease]
lean_lib «Definitions» where
  srcDir := "vendor"
  globs := #[.submodules `Definitions]
lean_lib «Proofs» where
  srcDir := "vendor"
  globs := #[.submodules `Proofs]
lean_lib «Theorems» where
  srcDir := "vendor"
  globs := #[.submodules `Theorems]
lean_lib «MathProofs» where
lean_lib «Statements» where
  globs := #[.submodules `Statements]
@[default_target]
lean_lib «Check» where
''')
    man = json.load(open(os.path.expanduser((os.environ.get("P2M_WORKSPACE") or sys.exit("set P2M_WORKSPACE to a Lake workspace pinned to Mathlib 0df444a")) + "/lake-manifest.json")))
    man["name"] = "math_proofs"
    write(L + "/lake-manifest.json", json.dumps(man, indent=1) + "\n")
    return L

def item_rows(p):
    # "helpers" (the Williams-variants mission, 2026-12-24): private helper theorems listed with the items, so that a
    # self-standing helper that no self-standing item imports is still built and checked
    return [it for it in p["items"] + p.get("helpers", []) if it["kind"] == "theorem"]

def main():
    L = lean_dir()
    notice_rows, all_self = [], []
    vendored = {pr["theorem_id"]: pr for pr in json.load(open(VEN + "/provenance.json"))}
    for p in MI:
        cfg = PAPERS[p["paper"]]; ns = p["namespace"]
        P = f"{CLONE}/prove2me/{cfg['slug']}"
        lean_only = p.get("layout") == "lean-only"
        if not lean_only: shutil.rmtree(P, ignore_errors=True)
        man_items, helpers = [], {}
        formal = []
        for it in item_rows(p):
            t = it["id"]; g = GROUP[t]["group"]; row = THM[t]["row"] if t in THM else None
            der = REL if g in SELF else FULL
            ch = der["choice"].get(t)
            acc = THM[t]["accepted"] if t in THM else []
            rec = dict(name=it["name"], theorem_id=t, role=it["role"], paper_label=it["paper_label"],
                       title=it["title"], group=g, status_at_export=row.get("status") if row else None,
                       visibility_at_export=row.get("visibility") if row else None,
                       statement_by=row.get("created_by_username") if row else None,
                       statement_created_at=row.get("created_at") if row else None,
                       accepted_submissions=[dict(submission_id=a["id"], author=a.get("username"),
                                                  submitted_at=a.get("created_at"), accepted_at=a.get("accepted_at"),
                                                  verdict="ACCEPTED") for a in acc],
                       used_submission=ch["sid"] if ch else None,
                       closure_theorems=GROUP[t].get("closure_release") if g in SELF else GROUP[t].get("closure_full"),
                       link=LINK_T.format(t))
            own = it["name"].startswith(ns + ".")
            if g in SELF:
                rec["lean_module"] = f"MathProofs.{it['name'].split('.')[0]}.{it['name'].split('.', 1)[1]}"
                rec["vendored_statement"] = f"lean/vendor/Theorems/Thm_{slug(it['name'])}.lean"
                rec["vendored_proof"] = f"lean/vendor/Proofs/Sol_{slug(it['name'])}.lean"
                if t not in vendored: raise SystemExit("self-standing item not vendored: " + it["name"])
                all_self.append((it["name"], t, it))
            if not own:
                rec["note"] = "reference to an item of another mission; its files are in that mission's directory"
            elif not lean_only:
                C = closure_of(der, t) if ch else {t}
                for u in C:
                    if u in THM and name(u).startswith(ns + ".") and u not in [x["id"] for x in item_rows(p)]:
                        prev = helpers.get(u)
                        if prev is None or (prev[0] is FULL and der is REL): helpers[u] = (der, t)
                if row:
                    write(f"{P}/statements/{it['name']}.lean", stmt_module(row))
                if ch:
                    write(f"{P}/submitted/{it['name']}.lean",
                          open(f"{EXP}/solutions/{ch['sid']}.lean", "rb").read(), binary=True)
            man_items.append(rec)
            other = NS_SLUG.get(it["name"].split(".")[0])
            if g in SELF:
                path = f"`lean/MathProofs/{it['name'].split('.')[0]}/{it['name'].split('.', 1)[1]}.lean`"
            elif g == "not-proved":
                path = f"(statement only: `prove2me/{cfg['slug']}/statements/{it['name']}.lean`)"
            elif own or other:
                path = f"`prove2me/{cfg['slug'] if own else other}/submitted/{it['name']}.lean`"
            else:
                path = "(Prove2Me only: an item of another, public mission; not copied here)"
            other = NS_SLUG.get(it["name"].split(".")[0])
            lab = it["paper_label"] or it["title"]
            if not own:
                lab += (" of the companion paper (cited here)" if other
                        else " (a theorem of another Prove2Me mission, cited here)")
            formal.append((lab, it["role"], it["name"], path, g, t))
        if lean_only:
            # helpers enter the statements file only when self-standing: the statements of the two GRH-proof helpers
            # p211w_case_one/_two import a bundle (ShuniaWilliams_G2b5_P16_CaseI) that imports theorems
            stmt_rows = [it for it in item_rows(p) if it in p["items"] or GROUP[it["id"]]["group"] in SELF]
            # a helper whose published statement imports another theorem's module (three helpers of the
            # frobenius-liars mission, 2026-12-27) cannot be stated with Mathlib alone; it is built and checked by
            # Check.lean like the others, and the statements file names it
            outside = [it for it in stmt_rows if it not in p["items"] and stmt_imports_theorems(it["id"])]
            stmt_rows = [it for it in stmt_rows if it not in outside]
            write(f"{L}/Statements/{ns}.lean", statements_file(p, stmt_rows, outside))
            continue
        man_helpers = []
        for u, (der, via) in sorted(helpers.items(), key=lambda kv: name(kv[0])):
            ch = der["choice"].get(u); row = THM[u]["row"]
            write(f"{P}/statements/{name(u)}.lean", stmt_module(row))
            if ch:
                write(f"{P}/submitted/{name(u)}.lean", open(f"{EXP}/solutions/{ch['sid']}.lean", "rb").read(),
                      binary=True)
            man_helpers.append(dict(name=name(u), theorem_id=u, role="helper (private child theorem)",
                                    status_at_export=row.get("status"), visibility_at_export=row.get("visibility"),
                                    used_submission=ch["sid"] if ch else None,
                                    accepted_submissions=[a["id"] for a in THM[u]["accepted"]],
                                    vendored=u in vendored, link=LINK_T.format(u)))
        defs = [it for it in p["items"] if it["kind"] == "definition"]
        own_defs = sorted(d for d in DEF if d == ns or d.startswith(ns + "T") or d.startswith(ns + "_"))
        man_defs = []
        for d in own_defs:
            r = DEF[d]["row"]
            write(f"{P}/definitions/Def_{d}.lean", r["definition"].rstrip("\n") + "\n")
            man_defs.append(dict(name=r["definition_name"], definition_id=r["definition_id"],
                                 created_by=r.get("created_by_username"), created_at=r.get("created_at"),
                                 visibility_at_export=r.get("visibility"), module=f"Definitions.Def_{d}"))
        manifest = dict(paper=cfg["dir"], mission_id=p["mission_id"], proposal_id=p["proposal_id"],
                        mission_name=p["mission_name"], namespace=ns,
                        exported="2026-12-23 (GET only)",
                        groups={k: v for k, v in GROUP_TEXT.items()
                                if k != "not-vendored" or any(r["group"] == k for r in man_items)},
                        items=man_items, helpers=man_helpers, definitions=man_defs)
        write(f"{P}/manifest.json", json.dumps(manifest, indent=1, ensure_ascii=False) + "\n")
        write(f"{P}/README.md", prove2me_readme(p, cfg, man_items, man_helpers, man_defs))
        write(f"{CLONE}/papers/{cfg['dir']}/FORMAL.md", formal_md(p, cfg, formal))
        # statements file, Mathlib only
        write(f"{L}/Statements/{ns}.lean", statements_file(p, item_rows(p)))
    # thin modules, MathProofs.lean, Check.lean
    seen = set(); mods = []
    for nm, t, it in all_self:
        if t in seen: continue
        seen.add(t)
        top, rest = nm.split(".", 1)
        mod = f"MathProofs.{top}.{rest}"
        g = GROUP[t]["group"]; pr = vendored[t]
        txt = (f"import Theorems.Thm_{slug(nm)}\n\n/-!\n# `{nm}`\n\n"
               f"{(it['paper_label'] + ': ') if it['paper_label'] else ''}{it['title'].split(' — ', 1)[-1]}\n\n"
               f"- Prove2Me theorem `{t}` ({LINK_T.format(t)}).\n"
               f"- Group: {GROUP_TEXT[g]}.\n"
               f"- Statement: `vendor/Theorems/Thm_{slug(nm)}.lean`, the published statement byte for byte, its "
               f"`sorry` replaced by the accepted proof.\n"
               f"- Proof: `vendor/Proofs/Sol_{slug(nm)}.lean`, accepted submission `{pr['submission_id']}` "
               f"by {pr['submission_author']}.\n"
               f"- Closure: {GROUP[t].get('closure_release')} Prove2Me theorems, all vendored under `vendor/`.\n-/\n")
        write(f"{L}/MathProofs/{top}/{rest}.lean", txt)
        mods.append((mod, nm))
    write(f"{L}/MathProofs.lean", "\n".join(f"import {m}" for m, _ in mods) + "\n")
    write(f"{L}/Check.lean", "\n".join(f"import {m}" for m, _ in mods) + "\n\n"
          + "\n".join(f"#print axioms {nm}" for _, nm in mods) + "\n")
    write(CLONE + "/NOTICE", notice(vendored))
    print("self-standing items", len(mods))

def stmt_imports_theorems(t):
    hd, _ = split_header(THM[t]["row"].get("preamble") or "") if t in THM else ([], [])
    return [m for l in hd if IMP.match(l) for m in l.split()[1:] if m.startswith("Theorems.")]

def statements_file(p, items, outside=()):
    defs_needed, seen = [], set()
    def adddef(d):
        if d in seen or d not in DEF: return
        seen.add(d)
        hd, _ = split_header(DEF[d]["row"]["definition"])
        for l in hd:
            for m in re.findall(r"Definitions\.Def_(\S+)", l): adddef(m)
        defs_needed.append(d)
    rows = [THM[it["id"]]["row"] for it in items if it["id"] in THM]
    for row in rows:
        hd, _ = split_header(row.get("preamble") or "")
        for l in hd:
            for m in re.findall(r"Definitions\.Def_(\S+)", l): adddef(m)
    mimports, bad = set(), []
    def mathlib_part(text, who):
        hd, bd = split_header(text)
        for l in hd:
            if IMP.match(l):
                for mod in l.split()[1:]:
                    if mod.startswith("Mathlib") or mod in ("Lean", "Batteries"): mimports.add(mod)
                    elif not mod.startswith("Definitions."): bad.append((who, mod))
        return "\n".join(bd).strip("\n")
    blocks = []
    for d in defs_needed:
        r = DEF[d]["row"]
        blocks.append(f"-- Definition bundle `{r['definition_name']}` (Prove2Me definition {r['definition_id']}), "
                      f"verbatim\n" + mathlib_part(r["definition"], d))
    for it in items:
        if it["id"] not in THM: continue
        row = THM[it["id"]]["row"]; g = GROUP[it["id"]]["group"]
        b = mathlib_part(row.get("preamble") or "", row["theorem_name"])
        blocks.append(f"-- {it['paper_label'] or it['title']}: `{row['theorem_name']}` (Prove2Me theorem "
                      f"{row['theorem_id']}); group: {GROUP_TEXT[g]}\nsection\n" + (b + "\n" if b else "")
                      + row["formal_statement"].strip("\n") + "\nend")
    if bad: raise SystemExit(f"non-Mathlib import in a statement: {bad[:3]}")
    hdr = ["", "/-!", f"# Statements of the Prove2Me mission `{p['mission_id']}`",
           "", f"{p['mission_name']}", "",
           "Generated by `tools/release_layout.py`. This file imports Mathlib only: the platform's definition bundles",
           "are inlined verbatim, and each statement is the published `formal_statement` verbatim, with its `sorry`.",
           "It states; it does not prove. The proofs of the self-standing items are checked by `Check.lean`; the",
           "others are on Prove2Me only (see `prove2me/`)."]
    if outside:
        hdr += ["", f"Not stated here: {len(outside)} helper theorem{'s' if len(outside) > 1 else ''} whose published "
                "statement imports another theorem's module, so",
                "that it cannot be stated with Mathlib alone: " + ", ".join(f"`{it['name']}`" for it in outside) + ".",
                "They are built and checked by `Check.lean` like the others; their statements are",
                "`vendor/Theorems/Thm_<name>.lean`."]
    hdr += ["-/"]
    return "\n".join(["import " + m for m in sorted(mimports)] + hdr) + "\n\n" + "\n\n".join(blocks) + "\n"

def prove2me_readme(p, cfg, items, helpers, defs):
    L = [f"# Prove2Me mission `{p['mission_id']}`", "", f"**{p['mission_name']}**", "",
         f"- Mission: `{p['mission_id']}` (proposal `{p['proposal_id']}`).",
         f"- Paper: [`papers/{cfg['dir']}/`](../../papers/{cfg['dir']}/).",
         "- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them, of every mission item",
         "  and private helper theorem of this namespace whose proof is used here.",
         "- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).",
         "- `definitions/`: the mission's own definition bundles.",
         "- `manifest.json`: ids, verdicts, dates, authors and group of each item.", "",
         "Groups: **H** = GRH as hypothesis only; **U** = unconditional; **G** = the closure contains the platform's",
         "proof of GRH (`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`): Prove2Me shortcut only, nothing of that",
         "closure is vendored; **O** = Open on Prove2Me.", "",
         "| Statement | Lean name | Group | Prove2Me | Submission used |", "|---|---|---|---|---|"]
    abbr = {"grh-hypothesis": "H", "unconditional": "U", "grh-proof": "G", "not-proved": "O", "not-vendored": "N"}
    for r in items:
        L.append(f"| {r['paper_label'] or r['title']} | `{r['name']}` | {abbr[r['group']]} | "
                 f"[{r['theorem_id'][:8]}]({r['link']}) | {('`' + r['used_submission'] + '`') if r['used_submission'] else '-'} |")
    L += ["", f"{len(helpers)} private helper theorems (children created by the mission's own reductions) are listed "
          "in `manifest.json`."]
    L += ["", "Each theorem's visibility on Prove2Me at export is in `manifest.json` (`visibility_at_export`).",
          "`tools/verify_prove2me.py` re-reads the status and visibility of every item (GET only)."]
    return "\n".join(L) + "\n"

def formal_md(p, cfg, formal):
    abbr = {"grh-hypothesis": "GRH as hypothesis", "unconditional": "unconditional",
            "grh-proof": "platform GRH proof in closure (Prove2Me only)", "not-proved": "Open, unused",
            "not-vendored": "closure not vendored (Prove2Me only)"}
    L = [f"# Formal verification of the statements of this paper", "",
         f"Prove2Me mission `{p['mission_id']}`. Paths are relative to the repository root. "
         "\"Self-standing\" items (GRH as hypothesis, or unconditional) are built from `lean/` with their whole "
         "Prove2Me closure vendored; the others are listed with their accepted submission under `prove2me/` and "
         "rest on Prove2Me's verification only. The self-standing items and their vendored closure were also compiled "
         "outside Prove2Me with stock Lean; see the repository README for what is and is not built, and "
         "`lean/CHECK-OUTPUT.txt` for the axioms of each built item.", ""]
    ft = p.get("formal_table")
    if not ft:
        L += ["| Statement | Role | Lean name | Repository path | Group |", "|---|---|---|---|---|"]
        for lab, role, nm, path, g, t in formal:
            L.append(f"| {lab} | {role} | [`{nm}`]({LINK_T.format(t)}) | {path} | {abbr[g]} |")
        return "\n".join(L) + "\n"
    # "formal_table" (2026-12-25): the rows of the paper's own table of formal counterparts, in its order, with its
    # statement labels and relations; every item of the mission must appear exactly once, and the paper's status
    # ("proved" / "not proved", and the mark for the platform's GRH proof) must agree with the computed group.
    by = {nm: (role, path, g, t) for lab, role, nm, path, g, t in formal}
    rows = ft["rows"]
    names = [r["name"] for r in rows]
    if sorted(names) != sorted(by) or len(set(names)) != len(names):
        raise SystemExit(f"formal_table of {p['namespace']} does not list each item once: "
                         f"{sorted(set(by) ^ set(names))}")
    want = {"proved": ("grh-hypothesis", "unconditional"), "proved, GRH proof": ("grh-proof",),
            "not proved": ("not-proved",)}
    bad = [r["name"] for r in rows if by[r["name"]][2] not in want[r["status"]]]
    if bad: raise SystemExit(f"formal_table status disagrees with the computed group: {bad}")
    L += [ft["intro"], "", "| Statement | Lean name | Relation | Repository path | Group |", "|---|---|---|---|---|"]
    for r in rows:
        role, path, g, t = by[r["name"]]
        L.append(f"| {r['label']} | [`{r['name']}`]({LINK_T.format(t)}) | {r['relation']} | {path} | {abbr[g]} |")
    L += [""] + ft["notes"]
    return "\n".join(L) + "\n"

def notice(vendored):
    L = ["math-proofs", "Copyright 2026 Vincent Mele", "",
         "The Lean code is licensed under the Apache License, Version 2.0 (LICENSE). The papers under papers/ (their TeX",
         "sources and PDFs) are licensed under CC BY 4.0 (LICENSES/CC-BY-4.0.txt). The programs, scripts and logs in",
         "papers/*/ancillary/ are licensed under the Apache License, Version 2.0 (LICENSE), not under CC BY 4.0.", "",
         "This repository vendors, under lean/vendor/, theorem statements, accepted proofs and definition bundles",
         "published on Prove2Me (https://prove2.me) by the users named below. Each is listed with its Prove2Me id,",
         "its author's username and a link. The vendored Proofs/ and Theorems/ modules carry mechanical edits made",
         "by tools/generate_lake.py (described there and in README.md). The published statements are verbatim.",
         "Every vendored file also begins with a comment that names its Prove2Me item (name, id, link), the author",
         "and date of its statement or bundle, the accepted submission used (id, author, dates), its licence and its",
         "mechanical edits (lean/vendor/CHANGES-FROM-PROVE2ME.md)."]
    rn = []
    if os.path.exists(VEN + "/generate_report.json"):
        rn = json.load(open(VEN + "/generate_report.json")).get("renames", [])
    if rn:
        bundles = sorted({e["module"].split(".")[-1][len("Def_"):] for r in rn for e in r["edited"]})
        L += [f"Apart from that comment, the definition bundles are verbatim except {len(bundles)}",
              f"({', '.join(bundles)}), in which {len(rn)} names are renamed to remove duplicate",
              "declarations; every change is listed in lean/vendor/CHANGES-FROM-PROVE2ME.md."]
    else:
        L += ["Apart from that comment, the definition bundles are verbatim."]
    L += ["",
          "Licences of the vendored items. Prove2Me's terms place public contributions under Apache-2.0 from",
          "2026-09-24 15:55 UTC. Items marked [pre-2026-09-24] below carry an earlier date (of the statement, the",
          "accepted proof or the bundle). Their licence status is not confirmed, and their authors may ask for them",
          "to be removed or relicensed.", "",
          "== Theorems (statement; accepted proof used) =="]
    CUT = "2026-09-24T15:55:00"
    early = lambda d: bool(d) and d[:19] < CUT
    for pr in sorted(vendored.values(), key=lambda x: x["name"]):
        fl = " [pre-2026-09-24]" if any(early(pr.get(k)) for k in ("created_at", "submitted_at", "accepted_at")) else ""
        L.append(f"{pr['name']}{fl}")
        L.append(f"  theorem {pr['theorem_id']}, statement by {pr['created_by']}; "
                 f"proof: submission {pr['submission_id']} by {pr['submission_author']}")
        L.append(f"  {LINK_T.format(pr['theorem_id'])}")
    L += ["", "== Definition bundles ==",
          "(Prove2Me shows no web page per definition bundle; each is read by id through the platform's API,",
          " GET https://prove2.me/api/v1/definitions/<id>, and appears on the pages of the theorems that import it.)"]
    for d in sorted(REL["definitions"]):
        r = DEF[d]["row"]
        fl = " [pre-2026-09-24]" if early(r.get("created_at")) else ""
        L.append(f"{r['definition_name']}{fl}")
        L.append(f"  definition {r['definition_id']}, by {r.get('created_by_username')}")
    return "\n".join(L) + "\n"

main()
