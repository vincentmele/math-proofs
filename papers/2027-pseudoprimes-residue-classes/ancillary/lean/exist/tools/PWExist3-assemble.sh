#!/bin/bash
# Stage 3: assembles PWExist3.lean = imports + the statement body of PWExist3Statement.lean (byte for byte) + the parts of
# PWExist3Parts/ (their `import` lines removed) + the headline theorems (PWExist3Headline.lean).
# The parts were developed one at a time, each importing the previous ones; this concatenation is the file that is compiled and
# recorded in compile-3.log.  The imported modules PWExistStatement, PWExist2bProp74, PWExist2b78, PWExist2a, PWBases, PWStable are
# the derived modules of derive-3.py (same module names as the committed files they come from).
set -e
cd "$(dirname "$0")/.."   # exist/
K=$(grep -n '^import Mathlib$' PWExist3Statement.lean | cut -d: -f1)
OUT=PWExist3.lean
{
  echo 'import Mathlib'
  echo 'import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_4_residues'
  echo 'import PWExistStatement'
  echo 'import PWExist2bProp74'
  echo 'import PWExist2b78'
  echo 'import PWExist2a'
  echo 'import PWBases'
  echo 'import PWStable'
  tail -n +$((K+1)) PWExist3Statement.lean
  for f in P1_chi P2a_adm P2b_flip P2c_l77 P3_core P4a_defs P4b_reduc P5a_thm18 P5b_thm11 P6_prop101; do
    echo
    echo "/- ===== part $f ===== -/"
    grep -v '^import ' PWExist3Parts/$f.lean
  done
  echo
  cat PWExist3Headline.lean
} > $OUT
echo "wrote $OUT ($(wc -l < $OUT) lines)"
