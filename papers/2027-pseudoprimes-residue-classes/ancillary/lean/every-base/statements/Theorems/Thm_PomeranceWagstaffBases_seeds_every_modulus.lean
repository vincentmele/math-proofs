import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

theorem seeds_every_modulus :
    ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
      Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ((Seeds m q₀ a₀ ℓ₀ x).ncard : ℝ) := by
  sorry

end PomeranceWagstaffBases
