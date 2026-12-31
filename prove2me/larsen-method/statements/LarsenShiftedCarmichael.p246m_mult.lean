import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_mult (z : ℝ) (hz : 0 < z) (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ))
    (M : ℕ) (hM : (M : ℝ) < (z / 2) ^ 4) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ p ∈ G, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), f q ≤
      3 * ∑ q ∈ Finset.Icc 1 M, f q := by
  sorry

end LarsenShiftedCarmichael
