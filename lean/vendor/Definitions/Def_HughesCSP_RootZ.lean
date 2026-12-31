/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_RootZ`, Prove2Me definition 437c27c9-a4df-5595-b872-b499b68be6b7
  https://prove2.me/api/v1/definitions/437c27c9-a4df-5595-b872-b499b68be6b7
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

def Z : Prop :=
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T → 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 →
    0 ≤ r → r < 1 →
    e1 ∈ Zset ν A B T s t0 r ∧ (∀ z ∈ Zset ν A B T s t0 r, Primitive z) ∧
    (∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
        tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16) ∧
    ∀ X : Data, ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr) ∧
  (∀ (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr Xr' : Data) (k : Kern) (R : ℕ),
    IsRootData X ν A B T s t0 r Xr → IsRootData X ν A B T s t0 r Xr' → sumG Xr k R = sumG Xr' k R)

end EngineRoot

end HughesCSP
