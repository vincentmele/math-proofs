/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_af998e056c10`, Prove2Me definition 4536db70-2295-5e5b-8b5e-41652b180316
  https://prove2.me/api/v1/definitions/4536db70-2295-5e5b-8b5e-41652b180316
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_7f04793dd8be
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
def upperLevelCutoff (X Q : Nat) : Nat :=
  Nat.ceil (upperLevelRatio (X : Real) (Q : Real))
end BombieriVinogradov.VaughanMeanValue
end
end
