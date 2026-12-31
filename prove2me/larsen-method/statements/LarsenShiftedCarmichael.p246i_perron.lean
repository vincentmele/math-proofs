import Mathlib

namespace LarsenShiftedCarmichael

theorem p246i_perron (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 1 < c)
    (y : ℝ) (hy : 0 < y) :
    ((∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = m} : ℝ) *
          (y - (m : ℝ)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (k : ℂ) + (t : ℂ) * Complex.I) *
        NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I) /
          ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)) := by
  sorry

end LarsenShiftedCarmichael
