import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_fiber (y z : ℝ) (hz : 0 < z) (hyz : y < 2 * (z / 2) ^ 7) (G : Finset ℕ)
    (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ)) (T : ℕ → Finset ℕ)
    (hT : ∀ p ∈ G, ∀ k ∈ T p, 1 ≤ k) (W : Finset ℕ)
    (hW : ∀ p ∈ G, ∀ k ∈ T p, 2 * p * k + 1 ∈ W) (hWy : ∀ q ∈ W, (q : ℝ) ≤ y) :
    ∑ p ∈ G, (T p).card ≤ 6 * W.card := by
  sorry

end LarsenShiftedCarmichael
