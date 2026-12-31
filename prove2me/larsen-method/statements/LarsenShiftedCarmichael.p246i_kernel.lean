import Mathlib

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246i_kernel (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ (Z₀ : ℝ) (F : ℝ → ℝ),
      |Z₀| ≤ Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K ∧
      (∀ w : ℝ, 0 < w → |F w| ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) *
          |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)))) ∧
      (∀ w z : ℝ, 0 < z → z ≤ w →
        |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * F (w + (l : ℝ) * z)| ≤
          ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
            w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) ∧
      (∀ y : ℝ, 0 < y →
        Summable (fun m : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
            ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) ∧
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) *
            (y - (m : ℝ)) ^ n / (n.factorial : ℝ) =
          dedekindZeta_residue K * y ^ (n + 1) / ((n + 1).factorial : ℝ) + Z₀ * y ^ n / (n.factorial : ℝ) +
            ∑' m : ℕ, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
              ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) := by
  sorry

end LarsenShiftedCarmichael
