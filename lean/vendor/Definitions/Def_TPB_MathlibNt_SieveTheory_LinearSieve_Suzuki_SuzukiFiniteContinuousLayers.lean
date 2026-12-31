/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers`, Prove2Me definition 8e5c54bc-8ce6-55f5-a736-81b3f3314742
  https://prove2.me/api/v1/definitions/8e5c54bc-8ce6-55f5-a736-81b3f3314742
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:21 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MeasureTheory intervalIntegral
open scoped Interval
def sourceEpsilon (n : ℕ) : ℕ := n % 2
noncomputable def dPowDensity (κ t : ℝ) : ℝ := κ * t ^ (κ - 1)
def baseLower (β s : ℝ) : ℝ := min s (β + 1)
def recursionLower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + sourceEpsilon n)) (β + n)
/-- Suzuki's normalized `fₙ`.  In the recursive case the source integrand is
`f_{n-1}(t-1)`, as in (9.2). -/
noncomputable def suzukiLayer (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s => (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t
/-- The source right-hand side `s^κ fₙ(s)` from (9.1)--(9.2).  This is kept as
an API in its own right, but its recursive integrand is the normalized preceding
layer, not the preceding numerator. -/
noncomputable def suzukiLayerNumerator (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s =>
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t
noncomputable def finiteSourceLayer (κ β : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if n % 2 = N % 2 then suzukiLayer κ β n s else 0
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end
