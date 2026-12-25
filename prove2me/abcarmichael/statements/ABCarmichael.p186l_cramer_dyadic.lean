import Mathlib
import Definitions.Def_HughesCSP_Cof2Defs
open Real Filter
open scoped Topology

namespace ABCarmichael

/-- Dyadic Cramér-model side: for fixed `α > 0` and `B ≥ 1`, with `w = (log x)^B`, the `Λ_w`-weighted count of
`n` with `x < n ≤ 2x`, `n - a` positive and `x^α`-smooth is `≫ x`. -/
theorem p186l_cramer_dyadic (a : ℤ) (α : ℝ) (hα : 0 < α) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
      c * x ≤ ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
        HughesCSP.Cof2.Lw (Real.log x ^ B) n *
          (if a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α
            then (1 : ℝ) else 0) := by
  sorry

end ABCarmichael
