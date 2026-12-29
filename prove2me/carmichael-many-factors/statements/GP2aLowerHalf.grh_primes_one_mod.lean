import Mathlib
import Definitions.Def_ABCarmichael

namespace GP2aLowerHalf

theorem grh_primes_one_mod (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) :
    ∃ Yθ : ℝ, ∀ Y : ℝ, Yθ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      0.29 * Y / ((d : ℝ) * Real.log Y) ≤
        ({p : ℕ | p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) := by
  sorry

end GP2aLowerHalf
