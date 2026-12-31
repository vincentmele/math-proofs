/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f`, Prove2Me definition db10d158-2315-5e8e-9bef-1f8c8f06e420
  https://prove2.me/api/v1/definitions/db10d158-2315-5e8e-9bef-1f8c8f06e420
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
open MeasureTheory intervalIntegral
open scoped Interval
noncomputable section
/-- Suzuki's ε_n (zero for even n, one for odd n). -/
def eps (n : ℕ) : ℕ := n % 2
/-- Closed envelope of Suzuki's parity domain.  For odd n this includes the
left endpoint β-1; the exact source domain below removes it. -/
def closedDomain (β : ℝ) (n : ℕ) : Set ℝ := Set.Ici (β - eps n)
/-- The exact parity domain I_n from Suzuki: `(β-1,∞)` for odd n and
`[β,∞)` for even n. -/
def parityDomain (β : ℝ) (n : ℕ) : Set ℝ :=
  if n % 2 = 1 then Set.Ioi (β - 1) else Set.Ici β
/-- Clipped lower endpoint, implementing the empty-interval convention. -/
def lower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + eps n)) (β + n)
/-- Correct normalized κ=1 layers.  In the recursive clause the integrand is
`layer β (n+1)`, not its weighted numerator. -/
noncomputable def layer (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => s⁻¹ * ∫ _t in min s (β + 1)..(β + 1), (1 : ℝ)
  | n + 2, s =>
      s⁻¹ * ∫ t in lower β s (n + 2)..(β + (n + 2)), layer β (n + 1) (t - 1)
structure Regular (β : ℝ) (n : ℕ) : Prop where
  continuous : ContinuousOn (layer β n) (closedDomain β n)
  nonneg : ∀ s ∈ closedDomain β n, 0 ≤ layer β n s
  weighted_antitone : AntitoneOn (fun s => s * layer β n s) (closedDomain β n)
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
/-- Exact parity domain for the dimension-one finite layer. -/
abbrev suzukiParityDomainOne := KappaOneModel.parityDomain
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end
