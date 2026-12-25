import Mathlib
import P2MRelease.Close
import Proofs.Sol_OddGoldbach19_cosecant_bound_of_cotangent_sharp
open scoped BigOperators ComplexConjugate

theorem OddGoldbach19.cosecant_bound_of_cotangent_sharp (C : ℝ)
    (hCot : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (θ δ : κ → ℝ) (v : κ → ℂ),
      (∀ r, 0 < δ r) → (∀ r, δ r ≤ 1) →
      (∀ r s, r ≠ s → ∀ m : ℤ, δ r ≤ |θ r - θ s + m|) →
      ‖∑ r, ∑ s, if r = s then (0 : ℂ) else
        v r * conj (v s) * ((Real.pi : ℂ) *
          Complex.cot ((Real.pi : ℂ) * ((θ r - θ s : ℝ) : ℂ)))‖ ≤
        C * ∑ r, ‖v r‖ ^ 2 / δ r)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ δ : ι → ℝ) (v : ι → ℂ)
    (hpos : ∀ r, 0 < δ r) (hunit : ∀ r, δ r ≤ 1)
    (hgap : ∀ r s, r ≠ s → ∀ m : ℤ, δ r ≤ |θ r - θ s + m|) :
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else
      v r * conj (v s) * ((Real.pi : ℂ) *
        (Complex.sin ((Real.pi : ℂ) * ((θ r - θ s : ℝ) : ℂ)))⁻¹)‖ ≤
      C * ∑ r, ‖v r‖ ^ 2 / δ r := by p2m_close @P2MRelease.sol_OddGoldbach19_cosecant_bound_of_cotangent_sharp
