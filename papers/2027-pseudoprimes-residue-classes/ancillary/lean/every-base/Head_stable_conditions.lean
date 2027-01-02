import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem stable_conditions :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m →
      (StablePW a r m ↔ LiftPW a r m (Nat.lcm m (2 * a ^ 2 * (a - 1)))) ∧
      (LiftPW a r m (Nat.lcm m (2 * a ^ 2 * (a - 1))) ↔ Target a r m) ∧
      (¬ Even (Nat.gcd r m) → (StablePW a r m ↔ PWConditions a r m)) := by
  intro a r m ha hm
  have hA := PWS.theoremA a r m ha hm
  exact ⟨hA.1, hA.2, fun hne => PWS.theoremA_odd a r m ha hm hne⟩

end PomeranceWagstaffBases
