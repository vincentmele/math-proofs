import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_class_count (W : ℕ) (hW : 0 < W) :
    ∃ C : ℝ, ∀ a : ℕ, Nat.Coprime a W → ∀ t : ℝ, 2 ≤ t →
      |((((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ) -
        (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient W : ℝ)| ≤ C * t / Real.log t ^ 2 := by
  sorry

end LarsenShiftedCarmichael
