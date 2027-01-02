#!/bin/bash
# Stage 2a: assembles PWExist2a.lean = imports + the statement body of PWExist2aStatement.lean (byte for byte)
# + the parts of PWExist2aParts/ (their `import` lines removed) + the headline theorems.
# The parts were developed one at a time, each importing the previous ones; this concatenation is the file that is
# compiled and recorded in compile-2a.log.
set -e
cd "$(dirname "$0")/.."   # exist/
K=$(grep -n '^import Mathlib$' PWExist2aStatement.lean | cut -d: -f1)
OUT=PWExist2a.lean
{
  echo 'import Mathlib'
  echo 'import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_4_residues'
  echo 'import PWExistOdd'
  echo 'import PWExistR1'
  tail -n +$((K+1)) PWExist2aStatement.lean
  for f in A_cyclotomic B0_basic B1_tools C1_res94 C2_pseudo C3_data C4_core D1_pm12 D2_auxprimes D3_alpha D4_reduc D5_theorem E1_lemmaC E2_controls; do
    echo
    echo "/- ===== part $f ===== -/"
    grep -v '^import ' PWExist2aParts/$f.lean
  done
  cat <<'EOT'

/-! ## The headline theorems (stage 2a): instantiation of the hypotheses by the accepted theorems of paper 242
and the stage-1 theorems -/

namespace PW2a

/-- Theorem 1.7 of the paper for the odd-covered bases.  Rests on `PW.prop74Odd` (stage 1, from 242's `p246f_general`
chain), `PW.lemma78Trivial` (stage 1, from `lemma_9_6_square_multiplier`) and
`LarsenShiftedCarmichael.lemma_9_4_residues`. -/
theorem theorem17Covered : Theorem17Covered :=
  theorem17Covered_of PW.prop74Odd PW.lemma78Trivial LarsenShiftedCarmichael.lemma_9_4_residues

/-- The printed conjecture of Pomerance and Wagstaff for every class with `g` odd, for odd-covered bases. -/
theorem corollaryOddCovered : CorollaryOddCovered := corollaryOddCovered_of theorem17Covered

end PW2a

#print axioms PW2a.theorem17Covered
#print axioms PW2a.corollaryOddCovered
#print axioms PW2a.lemmaZPlus
#print axioms PW2a.lemmaC
#print axioms PW2a.lemma79Prime
#print axioms PW2a.control_341
#print axioms PW2a.control_OddCovered_2
#print axioms PW2a.control_not_OddCovered_12
#print axioms PW2a.control_not_OddCovered_144
#print axioms PW2a.control_hyp_2_15_36
#print axioms PW2a.control_fail_15_20
#print axioms PW2a.control_ZPlus_k_dvd
#print axioms PW2a.control_C
EOT
} > $OUT
echo "wrote $OUT ($(wc -l < $OUT) lines)"
