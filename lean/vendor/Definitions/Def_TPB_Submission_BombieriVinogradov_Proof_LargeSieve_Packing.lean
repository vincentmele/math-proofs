/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Packing`, Prove2Me definition 38e98f25-9497-54cd-86c1-99c746df4f11
  https://prove2.me/api/v1/definitions/38e98f25-9497-54cd-86c1-99c746df4f11
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- The index of the half-open interval of width `delta` containing `x`. -/
def packingBin (delta x : Real) : Nat := Nat.floor (x / delta)
/-- The two pointwise Fejer bounds expressed at the `k`-th separation bin. -/
def fejerRankMajorant (N : Nat) (delta : Real) (k : Nat) : Real :=
  if k = 0 then 0
  else min (2 * (N : Real))
    (1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2))
end BombieriVinogradov.LargeSieve
end
end
