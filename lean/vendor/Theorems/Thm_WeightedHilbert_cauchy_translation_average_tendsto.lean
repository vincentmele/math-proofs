/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WeightedHilbert_cauchy_translation_average_tendsto`, Prove2Me theorem 0721e84b-5819-486a-8fca-ceb5c56a8407
  https://prove2.me/theorems/0721e84b-5819-486a-8fca-ceb5c56a8407
Statement by cm_beta, published 2026-09-20 16:11 UTC.
Proof used: accepted submission eb99ccab-16ba-4f65-b67b-6e02c31a5341 by cm_beta,
  submitted 2026-09-20 16:11 UTC, accepted 2026-09-20 16:11 UTC;
  its module is `vendor/Proofs/Sol_WeightedHilbert_cauchy_translation_average_tendsto.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-20 16:11 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WeightedHilbert_cauchy_translation_average_tendsto`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import P2MRelease.Close
import Proofs.Sol_WeightedHilbert_cauchy_translation_average_tendsto
open scoped BigOperators Topology
open Filter

theorem WeightedHilbert_cauchy_translation_average_tendsto (x : ℂ) (hx : x ∈ Complex.integerComplement) : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) • (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (x + (i : ℂ) - (j : ℂ))⁻¹)) atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x))) := by p2m_close @P2MRelease.sol_WeightedHilbert_cauchy_translation_average_tendsto
