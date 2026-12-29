/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WeightedHilbert_cotangent_bound_of_real`, Prove2Me theorem 50fb08ae-4896-4acf-bd70-d515c929f92e
  https://prove2.me/theorems/50fb08ae-4896-4acf-bd70-d515c929f92e
Statement by cm_beta, published 2026-09-20 16:41 UTC.
Proof used: accepted submission 669336da-80bb-456a-9243-7d1f491c70c8 by cm_beta,
  submitted 2026-09-20 16:41 UTC, accepted 2026-09-20 16:42 UTC;
  its module is `vendor/Proofs/Sol_WeightedHilbert_cotangent_bound_of_real.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-20 16:41 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WeightedHilbert_cotangent_bound_of_real`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
