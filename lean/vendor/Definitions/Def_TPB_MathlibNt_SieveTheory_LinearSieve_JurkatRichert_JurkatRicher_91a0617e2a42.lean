/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42`, Prove2Me definition 27ec1abf-4702-5547-8888-04adbf0b7937
  https://prove2.me/api/v1/definitions/27ec1abf-4702-5547-8888-04adbf0b7937
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:45 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
/-- `false` selects the upper function; `true` selects the lower function. -/
def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A
/-- Finite method of steps for the weighted pair. The denominator is truncated
only outside the domain of integration, where its value is immaterial. -/
def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)
/-- A globally defined weighted function, requiring only finitely many integrals
at any argument. The ceiling is only a choice of a sufficiently large step. -/
def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u
/-- The globally continuous delayed integrand, including an irrelevant extension
to the left of the initial endpoint. -/
def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)
/-- The unweighted delay pair with arbitrary initial upper constant. -/
def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u
/-- The normalization constant from Jurkat--Richert (5.5). -/
def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
/-- The actual global upper delay function, constructed by finite method of steps.
This is not the legacy placeholder `sieveFunctionF`. -/
def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false
/-- The actual global lower delay function, constructed by finite method of steps.
This is not the legacy placeholder `sieveFunctionf`. -/
def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
