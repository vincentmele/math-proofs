/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_MsTargets`, Prove2Me definition 8b14deb7-2a48-5e9d-8c60-3a10cc138fe9
  https://prove2.me/api/v1/definitions/8b14deb7-2a48-5e9d-8c60-3a10cc138fe9
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:41 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_MsDefs
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-! Target shapes of Mellin. Statements only. -/

namespace ArcsMS

/-- Mellin: lem:mellin (lines 870-879) from lem:mstt. -/
def Mellin : Prop := MsttBody → MellinBody

end ArcsMS

end HughesCSP
