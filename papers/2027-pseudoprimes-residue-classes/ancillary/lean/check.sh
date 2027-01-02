#!/usr/bin/env bash
# check.sh: the checks of this folder that are not Lake targets. Run it after `lake build` (README.md), from anywhere:
#   bash check.sh 2>&1 | tee check.log
# 1. the files that the build replaces by derived modules of the same names, compiled on their own (PWExistR1.lean and
#    PWExist2a.lean as in the stage-2a compile: the original PWExist2a.lean imports the derived PWExistR1);
# 2. the must-fail controls (each must be rejected by Lean);
# 3. the sixteen statement files (with `sorry` in place of the proof), compiled;
# 4. the copy checks: each proof file repeats its statement file byte for byte;
# 5. the derived modules of build/ are what exist/tools/derive.py and exist/tools/PWExist2a-derive-stage1.sh make
#    from the files of this folder.
# Ends with "ALL LEAN CHECKS PASSED" or "SOME LEAN CHECKS FAILED" (exit 1).
set -u
cd "$(dirname "$0")"
fail=0
bad() { echo "   FAIL: $*"; fail=1; }
lean1() {  # file, expected outcome: ok | sorry | reject
  local f=$1 exp=$2 out rc e s
  out=$(lake env lean "$f" 2>&1); rc=$?
  e=$(printf '%s\n' "$out" | grep -c ': error'); s=$(printf '%s\n' "$out" | grep -c -E "declaration uses [\`']sorry")
  echo "== $f: exit $rc, errors $e, sorry warnings $s (expected: $exp)"
  printf '%s\n' "$out" | grep -E "depends on axioms|does not depend on any axioms" | sed 's/^/   /'
  case $exp in
    ok)     [ "$rc" = 0 ] && [ "$s" = 0 ] || bad "$f" ;;
    sorry)  [ "$rc" = 0 ] && [ "$s" -ge 1 ] || bad "$f" ;;
    reject) printf '%s\n' "$out" | grep ': error' | head -2 | cut -c1-200 | sed 's/^/   /'
            [ "$rc" != 0 ] && [ "$e" -ge 1 ] || bad "$f was not rejected" ;;
  esac
}
echo "# check.sh: $(lean --version 2>/dev/null | head -1)"
echo "## 1. files compiled on their own (the build uses derived modules of the same names, build/)"
for f in PWStable.lean PWBases.lean exist/PWExistR1.lean exist/PWExist2a.lean exist/PWExist2bProp74.lean exist/PWExist2b78.lean; do lean1 $f ok; done
echo "## 2. must-fail controls"
for f in every-base/checks/Check5b_MUSTFAIL.lean every-base/checks/Control5b_MUSTFAIL.lean \
         every-base/checks/MustFail_residues_no_R2.lean every-base/checks/MustFail_odd_no_parity.lean \
         every-base/checks/MustFail_even_no_IIIstar.lean; do lean1 $f reject; done
echo "## 3. the sixteen statement files (sorry in place of the proof)"
for f in every-base/statements/Theorems/*.lean; do lean1 "$f" sorry; done
echo "## 4. copy checks"
python3 -I - <<'EOF' || fail=1
import os, re, sys
bad = 0
def lines(p): return open(p, encoding="utf-8").read().split("\n")
def prefix(stmt, proof, n):   # the statement file is the first n lines of the proof file
    global bad
    ok = lines(proof)[:n] == lines(stmt)[:n] and len(lines(stmt)) <= n + 1
    print(("OK      " if ok else "DIFFERS ") + f"{proof}: its first {n} lines are {stmt}"); bad += not ok
def body(stmt, proof):        # everything after the statement file's `import Mathlib` follows the proof file's imports
    global bad
    s, p = lines(stmt), lines(proof)
    k = s.index("import Mathlib"); lst = max(i for i, l in enumerate(p) if l.startswith("import "))
    b = s[k + 1:]
    ok = p[lst + 1:lst + 1 + len(b)] == b
    print(("OK      " if ok else "DIFFERS ") + f"{proof}: repeats the {len(b)} lines of {stmt} after its imports"); bad += not ok
prefix("PWStatement.lean", "PWDisproof.lean", 167)
prefix("PWStableStatement.lean", "PWStable.lean", 116)
prefix("PWBasesStatement.lean", "PWBases.lean", 187)
body("exist/PWExist2aStatement.lean", "exist/PWExist2a.lean")
body("exist/PWExist2bStatement.lean", "exist/PWExist2bProp74.lean")
body("exist/PWExist2bStatement78.lean", "exist/PWExist2b78.lean")
body("exist/PWExist3Statement.lean", "exist/PWExist3.lean")
body("exist/PWExist4Statement.lean", "exist/PWExist4.lean")
# stage 5: each Head_<item> is the statement file of the item with extra imports and a proof in place of `  sorry`
T = "every-base/statements/Theorems"
for f in sorted(os.listdir("every-base")):
    if not f.startswith("Head_"): continue
    it = f[5:-5]
    stmt = open(f"{T}/Thm_PomeranceWagstaffBases_{it}.lean", encoding="utf-8").read()
    head = open(f"every-base/{f}", encoding="utf-8").read()
    a, b = stmt.split("  sorry"); ns = stmt.index("namespace")
    kl = [l for l in stmt[:ns].split("\n") if l.startswith("import ")]
    hl = [l for l in head[:head.index("namespace")].split("\n") if l.startswith("import ")]
    ok = a[ns:] in head and head.endswith(b) and hl[:len(kl)] == kl
    print(("OK      " if ok else "DIFFERS ") + f"every-base/{f}: the statement of {T}/Thm_PomeranceWagstaffBases_{it}.lean"); bad += not ok
# stage 5b: each proof file repeats the statement (from `theorem <name>` to the line ending with `:= by`)
def stmt(p, name):
    L = lines(p); i = next(k for k, l in enumerate(L) if re.match(r"theorem " + name + r"\b", l))
    j = next(k for k in range(i, len(L)) if L[k].rstrip().endswith(":= by")); return L[i:j + 1]
for name, f in [("kummer_cyclotomic_degree", "PWChebDegree"), ("kummer_cyclotomic_automorphism", "PWChebAuto"),
                ("power_residue_primes_of_frobenius", "PWChebFrob"), ("power_residue_primes", "PWChebMain")]:
    ok = stmt(f"{T}/Thm_PomeranceWagstaffBases_{name}.lean", name) == stmt(f"every-base/{f}.lean", name)
    print(("OK      " if ok else "DIFFERS ") + f"every-base/{f}.lean: the statement of {name}"); bad += not ok
sys.exit(1 if bad else 0)
EOF
echo "## 5. derived modules"
t=$(mktemp -d)
python3 -I exist/tools/derive.py . "$t" > /dev/null || bad "derive.py"
bash exist/tools/PWExist2a-derive-stage1.sh "$t" > /dev/null || bad "PWExist2a-derive-stage1.sh"
for m in PWExist2bProp74 PWExist2b78 PWExist2a PWBases PWStable PWExistR1; do
  cmp -s "$t/$m.lean" "build/$m.lean" && echo "OK      build/$m.lean = derive.py output" || bad "build/$m.lean differs from derive.py output"
done
rm -rf "$t"
[ $fail = 0 ] && echo "ALL LEAN CHECKS PASSED" || { echo "SOME LEAN CHECKS FAILED"; exit 1; }
