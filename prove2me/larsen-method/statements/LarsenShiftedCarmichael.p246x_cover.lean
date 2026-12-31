import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_cover (z : ℝ) (hz : 1 < z) (K B : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ Even k ∧ ∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p)
    (Bb : ℝ) (hB : ∀ b ∈ B, 0 < b ∧ (b : ℝ) < Bb) (x R η : ℝ) (hx : 0 ≤ x)
    (hKx : ∀ k ∈ K, (k : ℝ) ≤ x) (hR : 0 < R) (hη : 0 < η) :
    ((K.filter fun k => ∃ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k ∧
        η * (B.card : ℝ) ≤ ((B.filter fun b => b % k ∈ S).card : ℝ)).card : ℝ) *
        (η ^ 2 * (B.card : ℝ) ^ 2 * R) ≤
      x * ((K.card : ℝ) * B.card + Bb ^ (Real.log 2 / Real.log z) * (B.card : ℝ) ^ 2) := by
  sorry

end LarsenShiftedCarmichael
