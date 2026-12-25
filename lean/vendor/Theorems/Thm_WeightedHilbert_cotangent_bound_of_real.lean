import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import P2MRelease.Close
import Proofs.Sol_WeightedHilbert_cotangent_bound_of_real
open scoped BigOperators ComplexConjugate

theorem WeightedHilbert_cotangent_bound_of_real (C : ℝ)
    (hH : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (freq δ : κ → ℝ) (v : κ → ℂ),
      Function.Injective freq → (∀ r, 0 < δ r) →
      (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
      ‖∑ r, ∑ s, if r = s then (0 : ℂ) else
        v r * conj (v s) / ((freq r - freq s : ℝ) : ℂ)‖ ≤
          C * ∑ r, ‖v r‖ ^ 2 / δ r)
    {ι : Type} [Fintype ι] [DecidableEq ι] (θ δ : ι → ℝ) (v : ι → ℂ)
    (hpos : ∀ r, 0 < δ r) (hunit : ∀ r, δ r ≤ 1)
    (hgap : ∀ r s, r ≠ s → ∀ m : ℤ, δ r ≤ |θ r - θ s + m|) :
    ‖∑ r : ι, ∑ s : ι, if r = s then (0 : ℂ) else
      v r * conj (v s) * ((Real.pi : ℂ) *
        Complex.cot ((Real.pi : ℂ) * ((θ r - θ s : ℝ) : ℂ)))‖ ≤
      C * ∑ r, ‖v r‖ ^ 2 / δ r := by p2m_close @P2MRelease.sol_WeightedHilbert_cotangent_bound_of_real
