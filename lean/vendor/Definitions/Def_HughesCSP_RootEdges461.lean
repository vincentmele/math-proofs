/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_RootEdges461`, Prove2Me definition 978c290b-37a9-5ffa-b2a4-51a48a6f9a8e
  https://prove2.me/api/v1/definitions/978c290b-37a9-5ffa-b2a4-51a48a6f9a8e
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:46 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_RootTargets461
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

namespace EngineRoot

open Reg Count Dirty Engine MeasureTheory

/-- No omission of any admissible list lies in the dyadic window. -/
def NoOmissionWindow461 (X : Data) (k : Kern) : Prop :=
  ∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ,
    IsOmission X G Dd → ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)

/-- Exact required empty-window conclusion. Remains an explicit proof obligation. -/
def EmptyWindow461 : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B L A0 : ℝ) (n : ℕ),
    NoOmissionWindow461 X k → 1 ≤ n →
    momentA X k L A0 ν A B n = 0 ∧
    (∀ (T s t0 r : ℝ) (Xr : Data), IsRootData X ν A B T s t0 r Xr → sumG Xr k n = 0) ∧
    (∀ (T : ℝ) (Xf : ℝ → ℝ → ℝ → Data),
      (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
        IsRootData X ν A B T s t0 r (Xf s t0 r)) →
      IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n) rootBox ∧
      (∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n) = 0)

end EngineRoot

end HughesCSP
