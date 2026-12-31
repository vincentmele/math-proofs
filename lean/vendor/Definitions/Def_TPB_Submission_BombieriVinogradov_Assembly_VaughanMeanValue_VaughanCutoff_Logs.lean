/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanCutoff_Logs`, Prove2Me definition ab89a2f2-46d6-5fb0-9863-89a2955de54f
  https://prove2.me/api/v1/definitions/ab89a2f2-46d6-5fb0-9863-89a2955de54f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
def vaughanLogScale (X Q : Nat) : Real :=
  Real.log ((X : Real) * (Q : Real))
end BombieriVinogradov.VaughanMeanValue
end
end
