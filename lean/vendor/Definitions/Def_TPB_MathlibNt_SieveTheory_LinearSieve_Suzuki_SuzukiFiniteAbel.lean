/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteAbel`, Prove2Me definition 21db6979-907c-5476-9e0f-716a2ef09995
  https://prove2.me/api/v1/definitions/21db6979-907c-5476-9e0f-716a2ef09995
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:55 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

section
namespace MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators
/-- Sum `(R x - R y) * g x` over consecutive nodes `x,y` of a finite list. -/
def finiteNodeAtomSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => (R x - R y) * g x + finiteNodeAtomSum R g (y :: xs)
  | _ => 0
/-- Sum `R y * (g y - g x)` over consecutive nodes `x,y` of a finite list. -/
def finiteNodeVariationSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => R y * (g y - g x) + finiteNodeVariationSum R g (y :: xs)
  | _ => 0
/-- Left-node finite Stieltjes sum with increments `F x - F y`. -/
def finiteNodeStieltjesSum {α A : Type*} [CommRing A]
    (F g : α → A) : List α → A
  | x :: y :: xs => g x * (F x - F y) + finiteNodeStieltjesSum F g (y :: xs)
  | _ => 0
/-- The exact main ratio `log z / log x`, with no domain convention imposed. -/
noncomputable def finiteNodeLogRatio (z x : ℝ) : ℝ :=
  Real.log z / Real.log x
/-- The main finite Stieltjes sum.  Explicitly, each adjacent pair `x,y`
contributes
`g x * (log z / log x - log z / log y)`.
This is the finite object to compare with the ordinary integral against
`log z / (x * (log x)^2) dx`. -/
noncomputable def finiteNodeMainRatioSum
    (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) : ℝ :=
  finiteNodeStieltjesSum (finiteNodeLogRatio z) g nodes
end MathlibNt.SieveTheory.LinearSieve
end
