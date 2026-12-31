/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_RootTargets461`, Prove2Me definition 45222ccf-aa8b-5484-a150-601a27785316
  https://prove2.me/api/v1/definitions/45222ccf-aa8b-5484-a150-601a27785316
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:45 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_EngineB
import Definitions.Def_HughesCSP_RootDefs
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

namespace EngineRoot

open Reg Count Dirty Engine

/-- The standing hypotheses (U1), (U2), (U5), the start and the kernel, in the forms of the closed nodes. -/
def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
  Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
  (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ

/-- R: (eq:rootmoment). -/
def R : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 < Cflat → 0 < cY → 0 < cθ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        1 ≤ R → (R : ℝ) ≤ Real.log x ^ (θ + 2 * κ) + 1 →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k R) rootBox ∧
        ‖momentA X k (Real.log x) A0 ν A B R -
            ((A * B / (Real.pi ^ 2 / 6) *
              ∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k R : ℝ) : ℂ)‖ ≤
          A * B * x ^ (-(1 / 4000 : ℝ))

/-- E: (eq:rootedge), for the raw and the comparison kernel. -/
def E : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat →
    0 < cY → 0 < cθ → (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ∃ Cedge x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        edgeMass X k ν A B (kNuRaw X k ν A B) ≤
          Cedge * (A * B) * (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
            x ^ (-(1 / 4000 : ℝ))) ∧
        edgeMass X k ν A B (kNuComp X k (Real.log x) A0 ν A B) ≤
          Cedge * (A * B) * (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
            x ^ (-(1 / 4000 : ℝ)))

end EngineRoot

end HughesCSP
