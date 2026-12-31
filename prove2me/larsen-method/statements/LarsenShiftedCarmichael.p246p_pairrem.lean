import Mathlib

namespace LarsenShiftedCarmichael

theorem p246p_pairrem (h M : ℕ) (a r : ℤ) (K₁ K₂ d : ℕ) (hh : 0 < h) (hM : 0 < M)
    (ha : a = 1 ∨ a = -1) (hK : K₁ ≤ K₂) (hd : Squarefree d)
    (hdq : ∀ q ∈ d.primeFactors, ¬ q ∣ 2 * h * M) :
    |(({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℕ) : ℝ) -
        2 ^ d.primeFactors.card * (((K₂ : ℝ) - K₁) / (M * d))| ≤ 2 ^ d.primeFactors.card := by
  sorry

end LarsenShiftedCarmichael
