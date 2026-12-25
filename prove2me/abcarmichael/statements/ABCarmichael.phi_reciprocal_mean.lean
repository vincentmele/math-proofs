import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem phi_reciprocal_mean (w : ℕ) (hw : 1 ≤ w) :
    ∃ κ γ C : ℝ, 0 < κ ∧ ∀ t : ℝ, 1 ≤ t →
      |(∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n w),
          (1 : ℝ) / (Nat.totient n : ℝ)) - (κ * Real.log t + γ)| ≤ C * t ^ (-(1 : ℝ) / 2) := by
  sorry

end ABCarmichael
