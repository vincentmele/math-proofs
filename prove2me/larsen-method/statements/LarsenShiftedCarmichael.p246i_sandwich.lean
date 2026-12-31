import Mathlib

namespace LarsenShiftedCarmichael

open NumberField nonZeroDivisors in
theorem p246i_sandwich (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn1 : 1 ≤ n) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
    z ^ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x} : ℝ) ≤
        ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) ∧
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) ≤
        z ^ n * (Nat.card {I : (Ideal (𝓞 K))⁰ //
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x + (n : ℝ) * z} : ℝ) := by
  sorry

end LarsenShiftedCarmichael
