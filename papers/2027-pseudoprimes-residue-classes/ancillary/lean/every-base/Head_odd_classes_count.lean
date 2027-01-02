import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWAux2
import PWOdd

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem odd_classes_count :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m → ¬ Even (Nat.gcd r m) → CondH a r m → CondG a r m →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ) := by
  intro a r m ha hm hg hH hG ε hε
  exact PW2a.theorem17_gen_of (PW2a.prop74Odd_of PW.prop74) (PW2a.lemma78Trivial_of PW.lemma78)
    LarsenShiftedCarmichael.lemma_9_4_residues a r m ha hm hg hH hG ε hε

end PomeranceWagstaffBases
