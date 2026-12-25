import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_log_lcm (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (α : ℝ) (hα : 0 < α) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α := by
  sorry

end ABCarmichael
