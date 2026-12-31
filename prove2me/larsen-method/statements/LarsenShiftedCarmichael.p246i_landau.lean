import Mathlib

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246i_landau (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (x z : ℝ) (hx : 2 * Real.sqrt |(discr K : ℝ)| ≤ x)
    (hz : z = |(discr K : ℝ)| ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) :
    |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) -
        dedekindZeta_residue K * x * z ^ n| ≤
      ((n : ℝ) * dedekindZeta_residue K +
          ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ n) * z ^ (n + 1) := by
  sorry

end LarsenShiftedCarmichael
