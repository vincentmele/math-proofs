/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `OddGoldbach19.cosecant_bound_of_cotangent_sharp`, Prove2Me theorem 35404275-f578-4f24-a91d-3e8fdc5999b8
  https://prove2.me/theorems/35404275-f578-4f24-a91d-3e8fdc5999b8
Statement by Yuxuan Xu, published 2026-10-30 16:37 UTC.
Proof used: accepted submission 3abdc8e3-cfe4-4080-87ef-b54f1c2a1753 by Yuxuan Xu,
  submitted 2026-10-30 16:39 UTC, accepted 2026-10-30 16:41 UTC;
  its module is `vendor/Proofs/Sol_OddGoldbach19_cosecant_bound_of_cotangent_sharp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-30 16:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_OddGoldbach19_cosecant_bound_of_cotangent_sharp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
