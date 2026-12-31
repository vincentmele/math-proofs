/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_LeanLabBV_PNTPort_StrongPNT_Auxiliary`, Prove2Me definition fe3bcc76-aa7f-5f13-a6c8-332af64671b4
  https://prove2.me/api/v1/definitions/fe3bcc76-aa7f-5f13-a6c8-332af64671b4
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 13:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 13:23 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-! Ported to LeanLabBV from PrimeNumberTheoremAnd commit c39a751132c88b6e8080b74c74023fd95b3d8be0,
   Apache License 2.0, original authors the PrimeNumberTheoremAnd project contributors.
   Changes: blueprint attributes and comments removed, import paths renamed, small fixes for
   Mathlib v4.35.0 listed in LeanLabBV/PNTPort/PLAN.md. This is reuse, not lab work. -/

/-!
### Auxiliary lemmas
-/

end HughesCSP

section

open HughesCSP

namespace Complex

end Complex

end

namespace HughesCSP

open DifferentiableAt in
lemma _root_.DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

end HughesCSP
