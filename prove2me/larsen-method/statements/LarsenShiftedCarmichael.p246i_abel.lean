import Mathlib

namespace LarsenShiftedCarmichael

theorem p246i_abel (a : ℕ → ℝ) (ha : ∀ m : ℕ, 0 ≤ a m) (B α : ℝ) (hα : 1 ≤ α)
    (hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, a m ≤ B * (k : ℝ) ^ α) :
    (∀ θ X : ℝ, 0 < θ → θ < 1 → α = 1 → 1 ≤ X →
        ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, a m * (m : ℝ) ^ (-θ) ≤ B / (1 - θ) * X ^ (1 - θ)) ∧
      (∀ θ X : ℝ, α < θ → 1 ≤ X →
        Summable (fun m : ℕ => a (m + 1) * ((m : ℝ) + 1) ^ (-θ)) ∧
          ∑' m : ℕ, (if X < (m : ℝ) + 1 then a (m + 1) * ((m : ℝ) + 1) ^ (-θ) else 0) ≤
            B * α * 2 ^ θ * (1 + 1 / (θ - α)) * X ^ (α - θ)) := by
  sorry

end LarsenShiftedCarmichael
