import Mathlib

namespace LarsenShiftedCarmichael

theorem p246g_l2_sieve_lower (S : BoundingSieve) (μ : ℕ → ℝ)
    (hμ : ∀ n : ℕ, n ∣ S.prodPrimes → ∑ d ∈ n.divisors, μ d ≤ if n = 1 then 1 else 0) :
    S.totalMass * S.mainSum μ - S.errSum μ ≤ S.siftedSum := by
  sorry

end LarsenShiftedCarmichael
