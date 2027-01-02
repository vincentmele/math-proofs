import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem characterization :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m →
      ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔
        ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
          (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m))) ∧
      (((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
          (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) ↔ CountForm a r m) := by
  sorry

end PomeranceWagstaffBases
