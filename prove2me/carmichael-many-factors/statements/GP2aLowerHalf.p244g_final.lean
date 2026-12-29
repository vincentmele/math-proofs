import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_final (E e₁ b ν' q s C : ℝ) (hE : E < e₁) (he₀ : 0 ≤ e₁) (he₁ : e₁ ≤ 1) (hb₀ : 0 ≤ b)
    (hb : b < 1) (hν' : 0 ≤ ν') (hq₀ : 0 ≤ q) (hνq : ν' + q < 1) (hq : 2 * q < 1) (hs : s < 1)
    (hC : 0 ≤ C) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ k R lam W : ℝ, 1 ≤ k → k ≤ Λ ^ b → 1 ≤ R →
      R ≤ Λ ^ ν' + 1 → 0 ≤ lam → lam ≤ C * Λ ^ q → W ≤ C * Λ ^ s →
      E * Λ ≤ e₁ * (Λ - R * lam) - k * Real.log (2 * k) -
        (Real.log 10 + (W + 7 * lam ^ 2) + Real.log (7 * lam + 1) + Real.log R / 2) := by
  sorry

end GP2aLowerHalf
