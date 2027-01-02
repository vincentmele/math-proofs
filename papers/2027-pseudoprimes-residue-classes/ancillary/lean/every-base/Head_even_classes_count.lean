import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWEven2
import PWAll

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem even_classes_count :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m → Even (Nat.gcd r m) → CondH a r m → CondIIIstar a r m →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ) := by
  intro a r m ha hm hev hH hIII ε hε
  exact PW2a.thm18_gen PW.prop74 PW.lemma78 ha hm hev hIII ε hε

end PomeranceWagstaffBases
