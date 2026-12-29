/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212d_class_c`, Prove2Me theorem 736e4cd4-4325-5dc4-ba29-0f81a6bd9545
  https://prove2.me/theorems/736e4cd4-4325-5dc4-ba29-0f81a6bd9545
Submission ee26f218-5624-49de-8c05-264964336628 by vincentmele,
  submitted 2026-12-25 00:48 UTC, accepted 2026-12-25 00:49 UTC.
Statement by vincentmele, published 2026-12-25 00:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212d_class_c`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212d_norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  have : phase θ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    unfold phase; congr 1; push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212d_class_c {k : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin k → ℕ) (L : ℕ) [NeZero L]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hcop : ∀ p ∈ P', Nat.Coprime p L)
    (hcopq : ∀ j, Nat.Coprime (qs j) L) (ϑ : DirichletCharacter ℂ L) (θ : ℝ) :
    (1 - 2 * ρ) ^ (P \ P').card *
      ‖(∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ) / 2)‖ ≤
      ABCarmichaelOmega.poolWeight P ρ ⟨ϑ.conductor, ϑ.primitiveCharacter⟩ θ *
        ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) *
          ABCarmichaelOmega.phase θ) / 2‖ := by
  classical
  have hphase := ABCarmichaelOmega.p212d_norm_phase θ
  have h1 : ∀ p ∈ P', ϑ (p : ZMod L) = ϑ.primitiveCharacter (p : ZMod ϑ.conductor) := by
    intro p hp
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
      (a := (p : ℤ)) (Nat.isCoprime_iff_coprime.2 (hcop p hp))
    simpa using this.symm
  have hq1 : ∀ j, ϑ ((qs j : ℕ) : ZMod L) =
      ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) := by
    intro j
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
      (a := ((qs j : ℕ) : ℤ)) (Nat.isCoprime_iff_coprime.2 (hcopq j))
    simpa using this.symm
  have lower : ∀ p : ℕ, 1 - 2 * ρ ≤
      ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ϑ.primitiveCharacter (p : ZMod ϑ.conductor) *
        ABCarmichaelOmega.phase θ‖ := by
    intro p
    have e1 : ‖(1 - (ρ : ℂ))‖ = 1 - ρ := by
      have : (1 - (ρ : ℂ)) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have e2 : ‖(ρ : ℂ) * ϑ.primitiveCharacter (p : ZMod ϑ.conductor) *
        ABCarmichaelOmega.phase θ‖ ≤ ρ := by
      rw [norm_mul, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hρ0]
      calc ρ * ‖ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ ≤ ρ * 1 :=
            mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _) hρ0
        _ = ρ := mul_one _
    have e3 := norm_sub_norm_le (1 - (ρ : ℂ))
      (-((ρ : ℂ) * ϑ.primitiveCharacter (p : ZMod ϑ.conductor) * ABCarmichaelOmega.phase θ))
    rw [sub_neg_eq_add, norm_neg, e1] at e3
    linarith
  have hsd : (1 - 2 * ρ) ^ (P \ P').card ≤ ∏ p ∈ P \ P',
      ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ϑ.primitiveCharacter (p : ZMod ϑ.conductor) *
        ABCarmichaelOmega.phase θ‖ := by
    calc (1 - 2 * ρ) ^ (P \ P').card = ∏ p ∈ P \ P', (1 - 2 * ρ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by linarith) (fun p _ => lower p)
  have ha : ∏ p ∈ P', ‖(ρ : ℂ) * (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ) +
        ((1 - ρ : ℝ) : ℂ)‖ =
      ∏ p ∈ P', ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ϑ.primitiveCharacter (p : ZMod ϑ.conductor) *
        ABCarmichaelOmega.phase θ‖ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [h1 p hp]
    congr 1
    push_cast
    ring
  have hb : ∏ j, ‖(1 + ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ) / 2‖ =
      ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) *
        ABCarmichaelOmega.phase θ) / 2‖ :=
    Finset.prod_congr rfl fun j _ => by rw [hq1 j]
  have hb0 : 0 ≤ ∏ p ∈ P', ‖(1 - (ρ : ℂ)) +
      (ρ : ℂ) * ϑ.primitiveCharacter (p : ZMod ϑ.conductor) * ABCarmichaelOmega.phase θ‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hq0 : 0 ≤ ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) *
        ABCarmichaelOmega.phase θ) / 2‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  unfold ABCarmichaelOmega.poolWeight
  try dsimp only
  rw [← Finset.prod_sdiff hPP, norm_mul, norm_prod, norm_prod, ha, hb]
  have key := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsd hb0) hq0
  linarith [key]
