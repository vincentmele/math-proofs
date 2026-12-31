/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_FareyRow`, Prove2Me definition 99bf5c8b-57bb-55a5-b210-65fe5bd6f0ed
  https://prove2.me/api/v1/definitions/99bf5c8b-57bb-55a5-b210-65fe5bd6f0ed
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Farey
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
/-- The explicit finite enumeration of all reduced Farey indices. -/
def fareyIndices (Q : Nat) : Finset (FareyIndex Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI : NeZero q.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp q.2).1⟩
    letI : Fintype (ZMod q.1)ˣ := Fintype.ofFinite _
    exact Finset.univ
def fareyRightNear {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x : Real) < (fareyValue y : Real) ∧
      (fareyValue y : Real) - (fareyValue x : Real) <= 1 / 2
def fareyRightFar {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x : Real) < (fareyValue y : Real) ∧
      1 / 2 < (fareyValue y : Real) - (fareyValue x : Real)
def fareyLeftNear {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y : Real) < (fareyValue x : Real) ∧
      (fareyValue x : Real) - (fareyValue y : Real) <= 1 / 2
def fareyLeftFar {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y : Real) < (fareyValue x : Real) ∧
      1 / 2 < (fareyValue x : Real) - (fareyValue y : Real)
end BombieriVinogradov.LargeSieve
end
end
