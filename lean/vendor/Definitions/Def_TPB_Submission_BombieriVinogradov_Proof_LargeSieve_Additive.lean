/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Additive`, Prove2Me definition 2c57e980-fe0c-5653-babf-29d2bab3dd23
  https://prove2.me/api/v1/definitions/2c57e980-fe0c-5653-babf-29d2bab3dd23
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

section
set_option autoImplicit false
namespace BombieriVinogradov.LargeSieve
/-- Circular distance between representatives in the half-open interval `[0, 1)`. -/
def ratCircleDistance (x y : Rat) : Real :=
  min |(x : Real) - (y : Real)| (1 - |(x : Real) - (y : Real)|)
end BombieriVinogradov.LargeSieve
end
