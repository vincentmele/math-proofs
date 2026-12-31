/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_aa54712cce9f`, Prove2Me definition d9b3e552-ff60-5662-92c4-1ea27716ed1c
  https://prove2.me/api/v1/definitions/d9b3e552-ff60-5662-92c4-1ea27716ed1c
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:19 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_583ba85b4aaf
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
def middleLevelCutoff (X : Nat) : Nat :=
  Nat.ceil (middleLevelRoot (X : Real))
end BombieriVinogradov.VaughanMeanValue
end
end
