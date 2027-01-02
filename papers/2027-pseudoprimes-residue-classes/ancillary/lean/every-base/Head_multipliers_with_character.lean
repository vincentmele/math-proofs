import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3

namespace PomeranceWagstaffBases

theorem multipliers_with_character :
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ), 0 < q → 4 ∣ q → χ ^ 2 = 1 →
      Int.gcd α q = 1 → 0 < G →
      (ResidueFactorization q χ α ↔ ∃ P : ℕ, IsMultiplier q χ α G P) := by
  exact PW.lemma78

end PomeranceWagstaffBases
