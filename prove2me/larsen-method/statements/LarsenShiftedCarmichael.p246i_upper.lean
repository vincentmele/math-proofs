import Mathlib

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246i_upper (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    dedekindZeta_residue K ≤ ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ (n - 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ Finset.Icc 1 k, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) ≤
          ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ (n - 1) * (k : ℝ) := by
  sorry

end LarsenShiftedCarmichael
