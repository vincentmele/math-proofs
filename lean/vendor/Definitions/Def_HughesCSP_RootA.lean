/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_RootA`, Prove2Me definition 15269e77-ea37-5c99-bc70-f1e6d6f66c76
  https://prove2.me/api/v1/definitions/15269e77-ea37-5c99-bc70-f1e6d6f66c76
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:45 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_RootDefs
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

namespace EngineRoot

open Reg Count Dirty Engine

def A : Prop :=
  ∀ (K0 : ℕ) (κ θ A0 E0 Cflat Cmain : ℝ), 1 ≤ K0 → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0))

end EngineRoot

end HughesCSP
