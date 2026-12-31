/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_EngineH`, Prove2Me definition 65306319-b2ef-5b5e-9dfb-cf7b7fc85b70
  https://prove2.me/api/v1/definitions/65306319-b2ef-5b5e-9dfb-cf7b7fc85b70
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:41 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_RegDefs
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
Frozen target H for EngineDet. Only statements, no proofs.
RegDefs is the byte-for-byte frozen module with SHA256
cb2fcd4ea9c8d8120546fe2bd0b17f945d3266b68007031bb642064bdd46dc45.
All real powers below have explicit real exponents.
-/

namespace Engine

open Matrix

/-- The three binding inequalities, followed by closed boundary conclusions.
The type is `Type` because this is the domain of the frozen `Reg.normSq`.
No nonemptiness, invertibility, or positivity hypothesis is imposed on A or f.
-/
def H : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (A : Matrix ι ι ℂ) (f h : ι → ℂ) (R : ℕ),
    1 ≤ R →
    let B := A * Aᴴ
    -- (a), the paper 1017-1019, in the goal's standard dot product.
    (star f ⬝ᵥ (B *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) ∧
    -- (b), the paper 1021.
    ‖star f ⬝ᵥ (A *ᵥ h)‖ ≤
      Real.sqrt (Reg.normSq h) * Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
        (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) ∧
    -- (c), the principal block in the paper 1013-1015.
    (∀ S : Finset ι, (∀ i : ι, i ∉ S → f i = 0) →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ≤
        (∑ i ∈ S, ((B ^ R) i i).re) * ∑ i ∈ S, ‖f i‖ ^ 2) ∧
    -- Bases of rpow are nonnegative: these are conclusions, not premises.
    0 ≤ Reg.normSq f ∧
    0 ≤ (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ∧
    -- If the norm is zero, the moment is zero. At R=1 the norm factors are 1.
    (Reg.normSq f = 0 →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re = 0 ∧
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) = (if R = 1 then 1 else 0) ∧
      Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) = (if R = 1 then 1 else 0)) ∧
    -- Zero moment powers vanish for every allowed R, including R=1.
    ((star f ⬝ᵥ ((B ^ R) *ᵥ f)).re = 0 →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) = 0 ∧
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) = 0)) ∧
  -- Closed scalar pins fix the R=1 exponent and the zero-power convention.
  (1 - 1 / (1 : ℝ) = 0) ∧
  ((1 - 1 / (1 : ℝ)) / 2 = 0) ∧
  ((0 : ℝ) ^ (0 : ℝ) = 1) ∧
  ((0 : ℝ) ^ (1 / (1 : ℝ)) = 0) ∧
  ((0 : ℝ) ^ (1 / (2 * (1 : ℝ))) = 0) ∧
  -- A scale pin for the imported squared norm; no replacement definition.
  Reg.normSq (fun _ : Fin 1 => (2 : ℂ)) = 4

end Engine

end HughesCSP
