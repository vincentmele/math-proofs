/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_EngineB`, Prove2Me definition 00de11cc-49ee-52e2-95ed-c076fb282472
  https://prove2.me/api/v1/definitions/00de11cc-49ee-52e2-95ed-c076fb282472
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:44 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_EngineDefs
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
Frozen target B, its non-vacuity instance, and edge controls.
Definitions only. Imports the recorded EngineDefs module (n16), byte for byte.
No target proof is included; the other family audits before proof work.
-/

namespace Engine

/-- f = exp(w_1), with zero-based Fin and the equality used only for typing. -/
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))

/-- The exact band, spacing, start and scale hypotheses consumed by B. -/
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y

/-- Edge values are conclusions, not assumptions excluding the edges. -/
def BZeroPins : Prop :=
  (0 : ℝ)⁻¹ = 0 ∧
  (0 : ℝ) ^ (-(1 / 3 : ℝ)) = 0 ∧
  Real.exp 0 ^ (-(1 / 3 : ℝ)) = 1 ∧
  (0 : ℝ) ^ (1 : ℝ) = 0 ∧
  (⌊Real.exp (0 : ℝ)⌋₊ : ℕ) = 1 ∧
  (⌊(0 : ℝ) ^ (1 : ℝ)⌋₊ : ℕ) = 0 ∧
  ENNReal.ofReal (-1 : ℝ) = 0 ∧
  (∀ C : ℝ, ENNReal.ofReal (C * (0 : ℝ) ^ (-(1 / 3 : ℝ))) = 0) ∧
  (∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data) (hX : X.K = K0),
    0 < BFirst K0 hK0 X hX ∧
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) = 0 →
      BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) = 1))

/-- Uniform bad-measure target. The constants precede all varying data. -/
def B : Prop :=
  BZeroPins ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      ∀ (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern)
        (G : Finset (Dirty.Site X)),
        Reg.IsG (Dirty.setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
        MeasureTheory.volume
          {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} ≤
          ENNReal.ofReal (Cbad * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)))

end Engine

end HughesCSP
