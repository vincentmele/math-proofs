import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

theorem residues_with_character :
    ∀ a q α : ℕ, 1 ≤ a → 0 < q → 4 * a ∣ q → Nat.Coprime α q → jacobiSym (a : ℤ) α = 1 →
      (((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∃ u : Fin (if α ≡ 1 [MOD 4] then 2 else 3) → ℕ,
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ α [MOD q]) ∧
      (¬ ((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∀ (k : ℕ) (u : Fin k → ℕ), 2 ≤ k →
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) → ¬ ∏ i, u i ≡ α [MOD q]) := by
  sorry

end PomeranceWagstaffBases
