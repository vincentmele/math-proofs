import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import P2MRelease.Close
import Proofs.Sol_WeightedHilbert_cauchy_translation_average_tendsto
open scoped BigOperators Topology
open Filter

theorem WeightedHilbert_cauchy_translation_average_tendsto (x : ℂ) (hx : x ∈ Complex.integerComplement) : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) • (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (x + (i : ℂ) - (j : ℂ))⁻¹)) atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x))) := by p2m_close @P2MRelease.sol_WeightedHilbert_cauchy_translation_average_tendsto
