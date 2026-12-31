import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_9_5_split_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ η₀ x₀ : ℝ, 0 < η₀ ∧ ∀ c : ℕ, Nat.Coprime c W → c % 4 = 1 → Nat.Coprime ((c + 1) / 2) (W / 2) →
      jacobiSym v ((c + 1) / 2) = 1 → ∀ x : ℝ, x₀ ≤ x →
        η₀ * x / Real.log x ^ ((3 : ℝ) / 2) ≤
          ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
            ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
