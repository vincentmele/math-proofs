/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Farey`, Prove2Me definition e54de2fe-cae1-58ea-b425-fa79f1bddb97
  https://prove2.me/api/v1/definitions/e54de2fe-cae1-58ea-b425-fa79f1bddb97
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

section
set_option autoImplicit false
namespace BombieriVinogradov.LargeSieve
/-- The reduced rational representative of a unit modulo `q`. -/
def unitFraction {q : Nat} (a : (ZMod q)ˣ) : Rat :=
  (a.val.val : Rat) / (q : Rat)
/-- The finite dependent index of reduced fractions with denominator at most `Q`. -/
abbrev FareyIndex (Q : Nat) :=
  Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ
/-- The rational value represented by a Farey index. -/
def fareyValue {Q : Nat} (i : FareyIndex Q) : Rat :=
  unitFraction i.2
end BombieriVinogradov.LargeSieve
end
