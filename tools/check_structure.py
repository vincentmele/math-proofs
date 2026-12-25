# Cheap structural checks of the generated Lake project (nothing is compiled).
#
# Usage: uv run python -I check_structure.py EXPORTDIR PROJECTDIR [--derivation FILE]
#
# 1. Imports: every `import` of every generated module names a generated module, or a module of Lean core or of a
#    Mathlib-pinned package (looked up as a file in the Prove2Me workspace's .lake/packages and the v4.33.1 toolchain).
# 2. Cycles: the import graph of the generated modules is acyclic (Kahn's algorithm).
# 3. Names: no public top-level declaration name (`alias` included) is declared by two generated modules (names reconstructed from
#    `namespace`/`section`/`end` and `_root_.`; private declarations are mangled per module and are skipped).
# 4. Statements: each Thm module, with its two added import lines removed and its proof put back to `sorry`, equals
#    the published preamble + "\n\n" + formal_statement byte for byte.
# 5. Forbidden tokens in Proofs/ and Definitions/ outside comments: sorry, admit, native_decide, axiom, and
#    `implemented_by`/`extern` (which would let compiled code into the kernel's trust only through native_decide).
# Also: Lean line counts, overall and for the subtree of OAI.NumberTheory.GRH.generalized_riemann_hypothesis.
import sys, os, re, json, glob
from collections import defaultdict, deque

EXP, PRJ = sys.argv[1], sys.argv[2]
# a Lake workspace pinned to Mathlib 0df444a (packages resolved) and the Lean v4.33.1 toolchain
WS = os.path.expanduser((os.environ.get("P2M_WORKSPACE") or sys.exit("set P2M_WORKSPACE to a Lake workspace pinned to Mathlib 0df444a"))) + "/.lake/packages"
TC = os.path.expanduser(os.environ.get("LEAN_TOOLCHAIN_DIR", "~/.elan/toolchains/leanprover--lean4---v4.33.1")) + "/lib/lean"
DERIV = sys.argv[sys.argv.index("--derivation") + 1] if "--derivation" in sys.argv else "derivation.json"
D = json.load(open(EXP + "/" + DERIV))
THM = {json.loads(l)["tid"]: json.loads(l) for l in open(EXP + "/theorems.jsonl")}
prov = json.load(open(PRJ + "/provenance.json"))
slug = lambda n: n.replace(".", "_")

def strip_comments(text):
    """Remove -- line comments and nested /- -/ block comments (and string literals), keeping newlines."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith('"', i):
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        if text.startswith("/-", i): depth += 1; i += 2; continue
        if depth and text.startswith("-/", i): depth -= 1; i += 2; continue
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i); i = n if j < 0 else j; continue
        if depth == 0 or text[i] == "\n": out.append(text[i])
        i += 1
    return "".join(out)

IMP = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(.*)$")
def header_imports(stripped):
    out = []
    for line in stripped.splitlines():
        s = line.strip()
        if not s or s in ("module", "prelude"): continue
        m = IMP.match(line)
        if not m: break
        out += m.group(1).split()
    return out

mods = {}
for f in glob.glob(PRJ + "/**/*.lean", recursive=True):
    rel = os.path.relpath(f, PRJ)
    if rel.startswith(".lake") or rel == "lakefile.lean": continue
    mods[rel[:-5].replace("/", ".")] = f
TEXT = {m: open(f).read() for m, f in mods.items()}
STRIPPED = {m: strip_comments(t) for m, t in TEXT.items()}

def external_ok(m):
    p = m.replace(".", "/")
    if os.path.exists(f"{TC}/{p}.olean"): return True
    for pkg in os.listdir(WS):
        if os.path.exists(f"{WS}/{pkg}/{p}.lean"): return True
    return False

# 1 + 2
unresolved, edges, ext = [], defaultdict(set), set()
for m, t in TEXT.items():
    for i in header_imports(STRIPPED[m]):
        if i in mods: edges[m].add(i)
        elif i.split(".")[0] in ("Theorems", "Definitions", "Proofs", "P2MRelease", "Statements", "Check"):
            unresolved.append((m, i))
        else:
            ext.add(i)
ext_bad = sorted(i for i in ext if not external_ok(i))
indeg = {m: 0 for m in mods}
for m in edges:
    for i in edges[m]: indeg[m] += 1
rev = defaultdict(set)
for m in edges:
    for i in edges[m]: rev[i].add(m)
q = deque(m for m, d in indeg.items() if d == 0); order = []
while q:
    m = q.popleft(); order.append(m)
    for u in rev[m]:
        indeg[u] -= 1
        if indeg[u] == 0: q.append(u)
cyclic = sorted(m for m in mods if m not in set(order))

# 3
DECL = re.compile(r"^\s*(?:(?:open\s[^\n]*?\sin|set_option\s+\S+\s+\S+\s+in)\s+)*(?:@\[[^\]]*\]\s*)*"
                  r"(?P<vis>private\s+|protected\s+)?(?:noncomputable\s+)?(?:unsafe\s+)?(?:partial\s+|nonrec\s+)?"
                  r"(?P<kw>theorem|lemma|def|abbrev|instance|structure|class(?:\s+inductive|\s+abbrev)?|inductive|opaque|axiom|alias)\s+"
                  r"(?P<name>[^\s:({\[]+)")
decl_by = defaultdict(list); unnamed_inst = 0
for m, t in TEXT.items():
    if m.split(".")[0] not in ("Theorems", "Definitions", "Proofs", "P2MRelease"): continue
    ns = []  # stack of (kind, name)
    for line in STRIPPED[m].splitlines():
        s = line.strip()
        mm = re.match(r"^(?:noncomputable\s+)?namespace\s+(\S+)", s)
        if mm: ns.append(("ns", mm.group(1))); continue
        mm = re.match(r"^(?:noncomputable\s+)?section\b\s*(\S*)", s)
        if mm and not s.startswith("section_"): ns.append(("sec", mm.group(1))); continue
        mm = re.match(r"^end\b\s*(\S*)$", s)
        if mm and ns: ns.pop(); continue
        mm = DECL.match(line)
        if not mm or (mm.group("vis") or "").startswith("private"): continue
        nm = mm.group("name")
        if mm.group("kw") == "instance" and (nm.startswith("(") or nm.startswith("[") or nm.startswith(":")):
            unnamed_inst += 1; continue
        if nm.startswith("_root_."): full = nm[len("_root_."):]
        else:
            pre = ".".join(".".join([x for k, x in ns if k == "ns"]).split(".")) if ns else ""
            full = (pre + "." if pre else "") + nm
        decl_by[full.replace("«", "").replace("»", "")].append(m)
dups = {n: sorted(set(ms)) for n, ms in decl_by.items() if len(set(ms)) > 1}

# 3b. A duplicate name breaks a build only where one module's import closure holds both declaring modules
# (Lean refuses to import two modules that declare the same constant).
idx = {m: k for k, m in enumerate(mods)}
reach = {}
for m in order:
    r = 1 << idx[m]
    for i in edges.get(m, ()): r |= reach[i]
    reach[m] = r
pairs = sorted({tuple(ms) for ms in dups.values()})
conflicts = []
for ms in pairs:
    bits = [1 << idx[x] for x in ms]
    hit = [m for m in order if all(reach[m] & b for b in bits)]
    minimal = [m for m in hit if not any(all(reach[i] & b for b in bits) for i in edges.get(m, ()))]
    names = sorted(n for n, v in dups.items() if tuple(v) == ms)
    conflicts.append(dict(modules=list(ms), names=names, importers_with_both=len(hit), first_clash=minimal,
                          check_lean_affected="Check" in hit))

# 4
stmt_bad = []
for p in prov:
    s = slug(p["name"]); t = TEXT.get(f"Theorems.Thm_{s}")
    row = THM[p["theorem_id"]]["row"]
    if t is None: stmt_bad.append((p["name"], "missing")); continue
    r = t.replace("import P2MRelease.Close\n", "", 1).replace(f"import Proofs.Sol_{s}\n", "", 1)
    proof = f"p2m_close @P2MRelease.sol_{s}"
    r = r.replace(f"(by {proof})", "sorry", 1) if f"(by {proof})" in r else r.replace(proof, "sorry", 1)
    want = (row.get("preamble") or "") + "\n\n" + row["formal_statement"]
    if not want.endswith("\n"): want += "\n"
    if r != want:
        # the header split may have moved the two import lines after a comment: compare without them anywhere
        stmt_bad.append((p["name"], "differs"))

# 5
bad_tokens = defaultdict(list)
TOK = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\s", re.M)
for m, t in TEXT.items():
    if m.split(".")[0] in ("Proofs", "Definitions", "Theorems"):
        for mt in TOK.finditer(STRIPPED[m]):
            bad_tokens[m].append(mt.group(0).strip())

# line counts
def nlines(m): return TEXT[m].count("\n")
allm = [m for m in mods if m.split(".")[0] in ("Theorems", "Definitions", "Proofs", "P2MRelease")]
total = sum(nlines(m) for m in allm)
by_kind = {k: sum(nlines(m) for m in allm if m.startswith(k + ".")) for k in ("Theorems", "Definitions", "Proofs", "P2MRelease")}
def subtree(root_mod):
    seen, st = set(), [root_mod]
    while st:
        m = st.pop()
        if m in seen: continue
        seen.add(m); st += [i for i in edges.get(m, ()) if i not in seen]
    return seen
grh = "Theorems.Thm_OAI_NumberTheory_GRH_generalized_riemann_hypothesis"
G = subtree(grh) if grh in mods else set()
gthm = sorted(m for m in G if m.startswith("Theorems."))
res = dict(modules=len(allm), modules_by_kind={k: sum(1 for m in allm if m.startswith(k + ".")) for k in by_kind},
           lines_total=total, lines_by_kind=by_kind,
           grh_subtree=dict(modules=len(G), theorems=len(gthm), lines=sum(nlines(m) for m in G),
                            lines_proofs=sum(nlines(m) for m in G if m.startswith("Proofs.")),
                            definitions=sum(1 for m in G if m.startswith("Definitions."))),
           check_imports_unresolved=unresolved, check_imports_external=len(ext), check_imports_external_missing=ext_bad,
           check_cycles=cyclic, check_duplicate_public_names=dups, duplicate_conflicts=conflicts, unnamed_instances_skipped=unnamed_inst,
           check_statements_not_identical=stmt_bad, check_forbidden_tokens={m: v for m, v in bad_tokens.items()},
           bytes_project=sum(os.path.getsize(f) for f in mods.values()))
json.dump(res, open(PRJ + "/structure_check.json", "w"), indent=1)
print(json.dumps({k: (v if not isinstance(v, (list, dict)) or len(v) < 12 else f"{len(v)} entries")
                  for k, v in res.items()}, indent=1))
