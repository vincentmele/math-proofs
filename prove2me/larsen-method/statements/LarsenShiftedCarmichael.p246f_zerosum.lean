import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_zerosum (L ℓ₀ : ℕ) (hL : 0 < L) (hℓ₀ : 0 < ℓ₀) (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Coprime p L)
    (J : ℕ) (hlam : 2 ≤ carLam L)
    (hnum : ((carLam L * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (carLam L : ℝ) ^ 2)
    (hJ : ⌈(J : ℝ) / 2⌉₊ + carLam L ^ 2 ≤ J) :
    ∃ Bf : Finset ℕ → Finset ℕ, ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ ⌈(J : ℝ) / 2⌉₊ ≤ (Bf T).card ∧
      (Bf T).card < ⌈(J : ℝ) / 2⌉₊ + carLam L ^ 2 ∧ (∏ p ∈ Bf T, p) ≡ 1 [MOD L] ∧
      (Bf T).card ≡ 0 [MOD ℓ₀] := by
  sorry

end LarsenShiftedCarmichael
