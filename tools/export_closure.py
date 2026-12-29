# Export the full dependency closure of paper 1's Prove2Me mission items (GET only), for a self-standing Lake release.
#
# Usage: uv run python -I export_closure.py ROOTS.json OUTDIR [--cache-decomps OLD_NODES.jsonl]
#            [--forbid NAME[,NAME...]] [--drop-ungrounded-roots] [--avoid-subs FILE] [--licence-cut ISO]
#            [--derivation-name FILE]
#   ROOTS.json: [[name, theorem_id], ...]
# Options added for the release (2026-12-23):
#   --forbid NAMES           theorems that may not be used: they get no rank, so the derivation is the least fixpoint
#                            of accepted proofs that avoids them (used with the platform's proof of GRH)
#   --drop-ungrounded-roots  roots that cannot be grounded under --forbid are reported and left out of the closure
#   --avoid-subs FILE        JSON list of submission ids never to choose (e.g. to steer around duplicate names)
#   --licence-cut ISO        prefer proofs accepted at or after this time: a proof accepted earlier is used only for
#                            a theorem that has no grounded later proof (two-pass derivation, see derive_licence)
#   --derivation-name FILE   name of the output file in OUTDIR (default derivation.json)
# Options added on 2026-12-27:
#   --pin FILE               a TSV with columns theorem_id and submission_id (a header line names them; other columns
#                            are ignored): for each listed theorem the derivation may use that accepted submission
#                            only. Used to vendor a tree of accepted proofs found and checked elsewhere (the GRH-closure
#                            check of mission 240, "tree B", which avoids the platform's proofs of GRH, ERH and RH).
#                            A pinned submission's text is fetched when neither it nor a decomposition is known, and a
#                            theorem whose cached accepted list lacks its pinned submission is read again.
#   --forbid-regex RE        also forbid every theorem whose name matches RE (Python re.search)
# Accepted lists are read with limit=200 (2026-12-27): the endpoint returns 50 entries by default.
#
# What it does (all requests are GET; 4 workers; every response is checkpointed to OUTDIR/*.jsonl, so a rerun resumes):
# 1. Walk. From the roots, follow every theorem a node may depend on: the theorem children of each ACCEPTED,
#    non-deprecated decomposition; the Theorems.* imports of the theorem's preamble; and, for an accepted submission
#    with no recorded decomposition, the Theorems.* imports parsed from its solution text (some such proofs import
#    theorems, e.g. triv_bound_zeta). Records per theorem: the search row (name, statement, preamble, author,
#    created_at, visibility, mathlib_rev) and the ACCEPTED submissions (id, username, created/accepted dates).
# 2. Derivation. A well-founded choice of one accepted proof per theorem: layer k holds the theorems that have a
#    proof whose imported theorems (and whose statement's imported theorems) all lie in layers < k. Each theorem gets
#    the proof of its first layer (ties: no theorem imports first, then the earliest accepted). Cycles in the record
#    are thus never used.
# 3. Texts. Fetches the chosen solution of every theorem in the closure of the roots under the chosen proofs, parses
#    its imports, and, if they differ from what was assumed (a decomposition can be stale or missing), records the
#    parsed imports and repeats step 2. Then fetches every Definitions.Def_* bundle imported anywhere in the closure
#    (solutions, preambles, other definitions), recursively; a definition's Theorems.* imports join the closure.
#    The theorems that a definition bundle imports (transitively) become extra statement dependencies of every
#    theorem whose statement or chosen proof imports the bundle; these constraints accumulate over the iterations
#    (2026-12-24; before, each iteration replaced them, and the Williams-variants export alternated between two
#    closures without reaching a fixpoint).
#    A theorem reached only through a definition bundle, or only through a parsed solution text, is walked even when
#    its record is already cached (2026-12-27). Before, only a theorem with no cached record was walked, so a run that
#    was stopped between fetching such records and walking them, then resumed, never walked their dependencies, and
#    those theorems stayed ungrounded (the mission 240 export: the `TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_*`
#    theorems imported by a definition bundle). Records already cached are not fetched again.
# 4. Rows. A theorem record read by id (GET /theorems/<id>) has no `created_by_username`; for every theorem of the
#    final closure whose record lacks it, the record is read again by exact name and the fuller row is appended
#    (2026-12-27; the generated files name each statement's author).
import sys, json, os, re, time, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p2m_get import get as _get   # GET only; token from PROVE2ME_TOKEN or PROVE2ME_CREDENTIALS, never refreshed
import urllib.parse

ROOTS, OUT = sys.argv[1], sys.argv[2]
def opt(flag, default=None):
    return sys.argv[sys.argv.index(flag) + 1] if flag in sys.argv else default
OLD = opt("--cache-decomps")
FORBID_NAMES = set(filter(None, (opt("--forbid") or "").split(",")))
DROP_UNGROUNDED = "--drop-ungrounded-roots" in sys.argv
AVOID_SUBS = set(json.load(open(opt("--avoid-subs")))) if opt("--avoid-subs") else set()
LIC_CUT = opt("--licence-cut")
DERIV_NAME = opt("--derivation-name", "derivation.json")
FORBID_RE = opt("--forbid-regex")
PIN = {}
if opt("--pin"):
    _rows = [l.rstrip("\n").split("\t") for l in open(opt("--pin")) if l.strip()]
    _h = _rows[0]; _ti, _si = _h.index("theorem_id"), _h.index("submission_id")
    PIN = {r[_ti]: r[_si] for r in _rows[1:]}
os.makedirs(OUT + "/solutions", exist_ok=True)
roots = json.load(open(ROOTS))
LOCK = threading.Lock()
NCALLS = [0]

def get(path):
    err = None
    for a in range(5):
        try:
            with LOCK: NCALLS[0] += 1
            return _get(path)
        except Exception as e:
            err = e
            if "404" in repr(e): raise
            time.sleep(2 * (a + 1))
    raise err

def jl_load(fn, key):
    d = {}
    if os.path.exists(fn):
        for l in open(fn):
            r = json.loads(l); d[r[key]] = r
    return d

def jl_append(fn, r):
    with LOCK, open(fn, "a") as f: f.write(json.dumps(r, ensure_ascii=False) + "\n")

IMP = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(.*)$")
def imports(text):
    """Module names imported by the header of a Lean file (stops at the first non-import, non-comment line)."""
    out, inblock = [], 0
    for line in text.splitlines():
        s = line.strip()
        if inblock:
            inblock += s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--"): continue
        if s.startswith("/-"):
            inblock = s.count("/-") - s.count("-/")
            continue
        if s in ("module", "prelude"): continue
        m = IMP.match(line)
        if not m: break
        out += [t for t in m.group(1).split("--")[0].split() if t]
    return out

def slug(name): return name.replace(".", "_")
thm_imp = lambda mods: [m[len("Theorems.Thm_"):] for m in mods if m.startswith("Theorems.Thm_")]
def_imp = lambda mods: [m[len("Definitions.Def_"):] for m in mods if m.startswith("Definitions.Def_")]

# ---------- caches ----------
F_THM, F_SOL, F_DEF, F_SLUG = OUT + "/theorems.jsonl", OUT + "/solutions.jsonl", OUT + "/definitions.jsonl", OUT + "/slugs.jsonl"
THM = jl_load(F_THM, "tid")         # tid -> {tid, row, accepted, decomps}
SOL = jl_load(F_SOL, "sid")         # sid -> {sid, imports, sha?}
DEF = jl_load(F_DEF, "slug")        # def slug -> {slug, row | error}
SLUG = {r["slug"]: r for r in jl_load(F_SLUG, "slug").values()}   # theorem slug -> {slug, tid, name}
OLDDEC = {}
if OLD:
    for l in open(OLD):
        r = json.loads(l); OLDDEC[r["tid"]] = r["n"]

def fetch_theorem(tid, name_hint=None):
    row = None
    if name_hint:
        try:
            q = get("/theorems?theorem_name=" + urllib.parse.quote(name_hint))
            row = next((t for t in q.get("theorems", []) if t["theorem_id"] == tid), None)
        except Exception: row = None
    if row is None:
        row = get(f"/theorems/{tid}")
    subs = get(f"/theorems/{tid}/submissions?status=ACCEPTED&limit=200"); subs = subs.get("submissions", subs)
    acc = [{k: s.get(k) for k in ("id", "username", "user_id", "status", "created_at", "accepted_at", "deprecated_at")}
           for s in subs if s.get("status") == "ACCEPTED" and not s.get("deprecated_at")]
    if tid in OLDDEC and OLD and not row["theorem_name"].startswith("ABCarmichael."):
        decs = [{"submission_id": p["submission_id"], "theorems": p["theorems"], "definitions": p["definitions"]}
                for p in OLDDEC[tid]["proofs"]]
        dsrc = "cache"
    else:
        dd = get(f"/theorems/{tid}/decompositions").get("decompositions", [])
        decs = [{"submission_id": d.get("submission_id"),
                 "theorems": [(c.get("theorem_id"), c.get("theorem_name")) for c in d["children"] if c.get("theorem_id")],
                 "definitions": [c.get("definition_name") for c in d["children"] if c.get("definition_id")]}
                for d in dd if not d.get("deprecated_at")]
        dsrc = "live"
    r = {"tid": tid, "row": row, "accepted": acc, "decomps": decs, "decomp_source": dsrc}
    jl_append(F_THM, r); THM[tid] = r
    return r

def fetch_solution(sid):
    c = get(f"/submissions/{sid}/solution")["content"]
    open(f"{OUT}/solutions/{sid}.lean", "w").write(c)
    r = {"sid": sid, "imports": imports(c)}
    jl_append(F_SOL, r); SOL[sid] = r
    return r

def resolve_slug(s):
    """Theorem slug -> (tid, name), via names seen so far, else exact-name and keyword search."""
    if s in SLUG: return SLUG[s]["tid"], SLUG[s]["name"]
    cands = []
    try:
        q = get("/theorems?limit=50&view=compact&q=" + urllib.parse.quote(s.replace("_", " ")))
        cands = [t for t in q.get("theorems", []) if slug(t["theorem_name"]) == s]
    except Exception: pass
    if not cands:  # try dotted variants: split at the first k underscores that precede a capital or a known namespace
        parts = s.split("_")
        for i in range(1, len(parts)):
            nm = ".".join(parts[:i]) + "." + "_".join(parts[i:])
            try:
                q = get("/theorems?theorem_name=" + urllib.parse.quote(nm))
                cands = [t for t in q.get("theorems", []) if slug(t["theorem_name"]) == s]
            except Exception: cands = []
            if cands: break
    if len(cands) != 1:
        r = {"slug": s, "tid": None, "name": None, "ncand": len(cands)}
    else:
        r = {"slug": s, "tid": cands[0]["theorem_id"], "name": cands[0]["theorem_name"]}
    jl_append(F_SLUG, r); SLUG[s] = r
    return r["tid"], r["name"]

def note_name(tid, name):
    if tid and name and slug(name) not in SLUG:
        r = {"slug": slug(name), "tid": tid, "name": name}; jl_append(F_SLUG, r); SLUG[slug(name)] = r

def fetch_def(s):
    row, err = None, None
    try:
        q = get("/definitions?definition_name=" + urllib.parse.quote(s))
        rows = [d for d in q.get("definitions", []) if slug(d["definition_name"]) == s]
        if not rows:
            q = get("/definitions?limit=50&q=" + urllib.parse.quote(s.replace("_", " ")))
            rows = [d for d in q.get("definitions", []) if slug(d["definition_name"]) == s]
        row = rows[0] if len(rows) == 1 else None
        if len(rows) != 1: err = f"{len(rows)} candidates"
        if row and "definition" not in row:
            row = get("/definitions/" + row["definition_id"])
    except Exception as e: err = repr(e)[:200]
    r = {"slug": s, "row": row, "error": err}
    jl_append(F_DEF, r); DEF[s] = r
    return r

# ---------- proof options of a theorem ----------
def stmt_text(row):
    # some statements carry their imports in formal_statement, with an empty preamble
    return (row.get("preamble") or "") + "\n" + (row.get("formal_statement") or "")

def stmt_deps(tid):
    n = THM[tid]; out = []
    for s in thm_imp(imports(stmt_text(n["row"]))):
        t, _ = resolve_slug(s); out.append(t or ("?" + s))
    return out

def proof_options(tid):
    """[(sid, [dep tids], source)] for each accepted submission whose imports are known."""
    n = THM[tid]; dec = {d["submission_id"]: d for d in n["decomps"] if d["submission_id"]}
    opts = []
    for s in n["accepted"]:
        sid = s["id"]
        if sid in SOL:   # parsed text wins over the record
            deps = []
            for sl in thm_imp(SOL[sid]["imports"]):
                t, _ = resolve_slug(sl); deps.append(t or ("?" + sl))
            opts.append((sid, deps, "text"))
        elif sid in dec:
            for t, nm in dec[sid]["theorems"]: note_name(t, nm)
            opts.append((sid, [t for t, _ in dec[sid]["theorems"]], "decomposition"))
    return opts

def undecomposed(tid):
    n = THM[tid]; dec = {d["submission_id"] for d in n["decomps"]}
    return [s["id"] for s in n["accepted"] if s["id"] not in dec]

def pool_map(f, xs):
    with ThreadPoolExecutor(4) as ex: return list(ex.map(f, xs))

# ---------- 1. walk ----------
WALKED = set()   # theorems whose dependencies have been walked in this run (2026-12-27)
def walk():
    for nm, tid in roots: note_name(tid, nm)
    frontier = [tid for _, tid in roots if tid not in WALKED]
    seen = set(WALKED)
    while frontier:
        need = [t for t in frontier if t not in THM and not t.startswith("?")]
        hint = {t: SLUG.get(s, {}).get("name") for s in SLUG for t in [SLUG[s]["tid"]]}
        pool_map(lambda t: fetch_theorem(t, hint.get(t)), need)
        # leaf texts: the first accepted submission with no decomposition
        leaves = [u[0] for t in frontier if t in THM for u in [undecomposed(t)] if u and u[0] not in SOL]
        pool_map(fetch_solution, leaves)
        nxt = []
        for t in frontier:
            if t in seen or t not in THM: continue
            seen.add(t); WALKED.add(t)
            for _, deps, _ in proof_options(t): nxt += deps
            nxt += stmt_deps(t)
        frontier = [t for t in set(nxt) if t not in seen and not t.startswith("?")]
        print(f"walk: {len(seen)} theorems, frontier {len(frontier)}, calls {NCALLS[0]}", flush=True)

# ---------- 2. derivation ----------
def forbidden_tids():
    return {t for t, n in THM.items() if n["row"]["theorem_name"] in FORBID_NAMES
            or (FORBID_RE and re.search(FORBID_RE, n["row"]["theorem_name"]))}

def early(sid, t):
    acc = next(s for s in THM[t]["accepted"] if s["id"] == sid)
    return bool(LIC_CUT) and (acc.get("accepted_at") or "")[:19] < LIC_CUT[:19]

def derive_once(extra_stmt_deps, allow_early):
    rank, choice = {}, {}
    forb = forbidden_tids()
    k = 0
    while True:
        k += 1; new = {}
        for t in THM:
            if t in rank or t in forb: continue
            sd = stmt_deps(t) + extra_stmt_deps.get(t, [])
            if not all(d in rank for d in sd): continue
            best = None
            for sid, deps, src in proof_options(t):
                if sid in AVOID_SUBS: continue
                if t in PIN and sid != PIN[t]: continue
                if not allow_early(t) and early(sid, t): continue
                if all(d in rank for d in deps):
                    acc = next(s for s in THM[t]["accepted"] if s["id"] == sid)
                    key = (len(deps) > 0, early(sid, t), acc.get("accepted_at") or "")
                    if best is None or key < best[0]: best = (key, sid, deps, src)
            if best: new[t] = best
        if not new: break
        for t, b in new.items():
            rank[t] = k; choice[t] = {"sid": b[1], "deps": b[2], "source": b[3]}
    return rank, choice

def derive(extra_stmt_deps):
    """Least-fixpoint derivation. With --licence-cut: pass 1 allows every accepted proof; pass 2 allows proofs
    accepted before the cut only for the theorems that pass 1 grounds but a derivation without early proofs does not.
    Every theorem grounded in pass 1 is grounded in pass 2 (its options are a superset of the restricted ones)."""
    if not LIC_CUT:
        return derive_once(extra_stmt_deps, lambda t: True)
    r_all, _ = derive_once(extra_stmt_deps, lambda t: True)
    r_late, _ = derive_once(extra_stmt_deps, lambda t: False)
    need = set(r_all) - set(r_late)
    return derive_once(extra_stmt_deps, lambda t: t in need)

def closure(choice, extra_stmt_deps):
    seen, st = set(), [t for _, t in roots if not (DROP_UNGROUNDED and t not in choice)]
    while st:
        t = st.pop()
        if t in seen: continue
        seen.add(t)
        if t not in THM: continue
        deps = (choice[t]["deps"] if t in choice else []) + stmt_deps(t) + extra_stmt_deps.get(t, [])
        st += [d for d in deps if d not in seen and not d.startswith("?")]
    return seen

def fill_rows(C):
    """Step 4: re-read by exact name the records of closure theorems that have no `created_by_username`."""
    def one(t):
        r = THM[t]; nm = r["row"]["theorem_name"]
        try:
            q = get("/theorems?theorem_name=" + urllib.parse.quote(nm))
            row = next((x for x in q.get("theorems", []) if x["theorem_id"] == t), None)
        except Exception: row = None
        if row and row.get("created_by_username"):
            # only the author fields are taken from the search row; the statement texts stay as read by id
            same = all((row.get(k) or "") == (r["row"].get(k) or "") for k in ("preamble", "formal_statement"))
            if not same: print("rows: statement texts differ between the two reads of", nm, flush=True)
            r2 = dict(r, row=dict(r["row"], created_by_username=row["created_by_username"],
                                  created_by=row.get("created_by")))
            jl_append(F_THM, r2); THM[t] = r2
    todo = [t for t in C if t in THM and not THM[t]["row"].get("created_by_username")]
    pool_map(one, todo)
    print(f"rows: {len(todo)} records re-read by name, {sum(1 for t in todo if THM[t]['row'].get('created_by_username'))} "
          f"now name their author", flush=True)

def prepare_pins():
    """Make every pinned submission an option: re-read accepted lists that lack it, fetch texts that are unknown."""
    if not PIN: return
    miss = [t for t in PIN if t not in THM]
    pool_map(lambda t: fetch_theorem(t), miss)
    relist = [t for t, sid in PIN.items() if t in THM and sid not in {a["id"] for a in THM[t]["accepted"]}]
    pool_map(lambda t: fetch_theorem(t, THM[t]["row"]["theorem_name"]), relist)
    bad = [t for t, sid in PIN.items() if sid not in {a["id"] for a in THM.get(t, {}).get("accepted", [])}]
    texts = [sid for t, sid in PIN.items() if t not in bad and sid not in SOL]
    pool_map(fetch_solution, texts)
    print(f"pins: {len(PIN)}; theorems fetched {len(miss)}, accepted lists re-read {len(relist)}, texts fetched "
          f"{len(texts)}; pinned submission not accepted: {len(bad)}", flush=True)
    for t in bad[:10]: print("  pin not accepted:", t, PIN[t], flush=True)

def main():
    walk()
    prepare_pins()
    extra = {}   # theorem -> theorems imported (transitively) by the definitions its statement or proof uses
    for it in range(10):
        rank, choice = derive(extra)
        C = closure(choice, extra)
        # 3a. texts of the chosen solutions
        pool_map(fetch_solution, [choice[t]["sid"] for t in C if t in choice and choice[t]["sid"] not in SOL])
        changed = [t for t in C if t in choice and choice[t]["source"] != "text"]
        # parsed texts may name theorems not yet walked
        newt = set()
        for t in C:
            if t in choice:
                for sl in thm_imp(SOL[choice[t]["sid"]]["imports"]):
                    tt, _ = resolve_slug(sl)
                    if tt and tt not in WALKED: newt.add(tt)
        # 3b. definitions, recursively
        dq = set()
        for t in C:
            if t not in THM: continue
            dq |= set(def_imp(imports(stmt_text(THM[t]["row"]))))
            if t in choice: dq |= set(def_imp(SOL[choice[t]["sid"]]["imports"]))
        done = set()
        while dq - done:
            todo = [d for d in dq - done if d not in DEF]
            pool_map(fetch_def, todo)
            for d in list(dq - done):
                done.add(d)
                if DEF[d]["row"]: dq |= set(def_imp(imports(DEF[d]["row"]["definition"])))
        def_thm = {}
        def dthm(d, stack=()):
            if d in def_thm: return def_thm[d]
            r = DEF.get(d, {}).get("row"); out = set()
            if r:
                mods = imports(r["definition"])
                for sl in thm_imp(mods):
                    tt, _ = resolve_slug(sl); out.add(tt or "?" + sl)
                    if tt and tt not in WALKED: newt.add(tt)
                for dd in def_imp(mods):
                    if dd not in stack: out |= dthm(dd, stack + (d,))
            def_thm[d] = out; return out
        extra2 = {}
        for t in C:
            if t not in THM: continue
            ds = set(def_imp(imports(stmt_text(THM[t]["row"]))))
            if t in choice: ds |= set(def_imp(SOL[choice[t]["sid"]]["imports"]))
            x = set().union(*[dthm(d) for d in ds]) if ds else set()
            if x: extra2[t] = sorted(x)
        print(f"iteration {it}: closure {len(C)}, chosen {sum(t in choice for t in C)}, re-derive for "
              f"{len(changed)} parsed texts, new theorems {len(newt)}, defs {len(done)}, def->thm {len(extra2)}",
              flush=True)
        if newt:
            pool_map(lambda t: fetch_theorem(t), [t for t in newt if t not in THM]); walk_more = list(newt)
            # walk the new ones fully
            global roots
            saved = roots; roots = [[None, t] for t in walk_more]; walk(); roots = saved
        # extra only grows (2026-12-24): a theorem whose definitions import theorems keeps that constraint even when
        # the constraint makes it ungrounded, so the iteration cannot alternate between a closure that uses such a
        # definition without its theorems and one that does not (it did, for the ShuniaWilliams_G2b5_* bundles)
        if not changed and not newt and all(set(v) <= set(extra.get(t, [])) for t, v in extra2.items()):
            break
        extra = {t: sorted(set(extra.get(t, [])) | set(extra2.get(t, []))) for t in set(extra) | set(extra2)}
    else:
        print("WARNING: no fixpoint after 10 iterations; the definitions list may not match the derivation", flush=True)
    rank, choice = derive(extra); C = closure(choice, extra)
    fill_rows(C)
    missing = sorted(t for t in C if t not in choice)
    dropped = [[nm, t] for nm, t in roots if t not in choice]
    json.dump({"roots": [[nm, t] for nm, t in roots if not (DROP_UNGROUNDED and t not in choice)],
               "dropped_roots": dropped, "forbid": sorted(FORBID_NAMES), "forbid_regex": FORBID_RE,
               "pins": len(PIN), "pin_file": os.path.basename(opt("--pin")) if opt("--pin") else None,
               "avoid_subs": sorted(AVOID_SUBS),
               "licence_cut": LIC_CUT, "rank": {t: rank.get(t) for t in C}, "choice": {t: choice.get(t) for t in C},
               "def_theorem_deps": extra, "definitions": sorted(done), "ungrounded": missing,
               "unresolved_slugs": sorted(s for s, r in SLUG.items() if not r["tid"]), "calls": NCALLS[0]},
              open(OUT + "/" + DERIV_NAME, "w"), indent=1)
    print("closure", len(C), "ungrounded", len(missing), "definitions", len(done), "calls", NCALLS[0])
    for nm, t in roots: print(" root", nm, "rank", rank.get(t), "grounded", t in choice)

main()
