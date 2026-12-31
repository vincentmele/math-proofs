import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_exc (x ε : ℝ) (p K : ℕ) (b : ℤ) (hx : 1 ≤ x) (hε : 0 < ε) (hxε : 2 ≤ x ^ ε)
    (hp : p.Prime) :
    ∃ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ) ∧ 1 < k ∧ ¬ p ∣ k ∧ Squarefree k) ∧
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        (T.card : ℝ) + 1 + x / p + 2 * x / x ^ ε := by
  sorry

end LarsenShiftedCarmichael
