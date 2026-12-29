/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212d_class_b`, Prove2Me theorem 61b619ce-cc6a-5bd6-85d3-bf284bb67ccd
  https://prove2.me/theorems/61b619ce-cc6a-5bd6-85d3-bf284bb67ccd
Submission ac84706c-6efd-4ce8-af15-d3d727ea3313 by vincentmele,
  submitted 2026-12-25 00:47 UTC, accepted 2026-12-25 00:48 UTC.
Statement by vincentmele, published 2026-12-25 00:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212d_class_b`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

private lemma p212d_factor (ρ : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(ρ : ℂ) * z + ((1 - ρ : ℝ) : ℂ)‖ ≤ Real.exp (-(ρ * (1 - ρ) * (1 - z.re))) := by
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at this; linarith
  have hsq : ‖(ρ : ℂ) * z + ((1 - ρ : ℝ) : ℂ)‖ ^ 2 ≤ Real.exp (-(ρ * (1 - ρ) * (1 - z.re))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, ← Real.exp_add]
    have h3 : -(ρ * (1 - ρ) * (1 - z.re)) + -(ρ * (1 - ρ) * (1 - z.re))
        = -(2 * (ρ * (1 - ρ) * (1 - z.re))) := by ring
    rw [h3]
    have h4 := Real.add_one_le_exp (-(2 * (ρ * (1 - ρ) * (1 - z.re))))
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    have key : (ρ * z.re - 0 * z.im + (1 - ρ)) * (ρ * z.re - 0 * z.im + (1 - ρ)) +
        (ρ * z.im + 0 * z.re + 0) * (ρ * z.im + 0 * z.re + 0) =
        -(2 * (ρ * (1 - ρ) * (1 - z.re))) + 1 := by linear_combination ρ ^ 2 * hz2
    rw [key]; exact h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by norm_num)).1 hsq

private lemma p212d_Pbound {ι : Type*} (I : Finset ι) (ρ : ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ I, ‖z i‖ = 1) :
    ‖∏ i ∈ I, ((ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ))‖
      ≤ Real.exp (-(ρ * (1 - ρ) * ∑ i ∈ I, (1 - (z i).re))) := by
  rw [norm_prod]
  calc ∏ i ∈ I, ‖(ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ)‖
      ≤ ∏ i ∈ I, Real.exp (-(ρ * (1 - ρ) * (1 - (z i).re))) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => p212d_factor ρ _ (hz i hi))
    _ = Real.exp (-(ρ * (1 - ρ) * ∑ i ∈ I, (1 - (z i).re))) := by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

private lemma p212d_Qbound {κ : Type*} (J : Finset κ) (z : κ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖∏ j ∈ J, ((1 + z j) / 2)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have h3 := norm_add_le (1 : ℂ) (z j)
  rw [norm_one] at h3
  rw [h2, div_le_one (by norm_num)]
  have := hz j
  linarith

private lemma p212d_norm_eq_one {L : ℕ} (ϑ : DirichletCharacter ℂ L) (p : ℕ) (hp : Nat.Coprime p L) :
    ‖ϑ (p : ZMod L)‖ = 1 := by
  have h : IsUnit (p : ZMod L) := (ZMod.isUnit_iff_coprime p L).2 hp
  have := ϑ.unit_norm_eq_one h.unit
  simpa using this

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212d_class_b {k : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin k → ℕ) (L : ℕ) [NeZero L]
    (D η ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hLD : (L : ℝ) ≤ D)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (ϑ : DirichletCharacter ℂ L)
    (hnot : (⟨ϑ.conductor, ϑ.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ∉
      ABCarmichael.exceptionalChars P D η) (θ : ℝ) :
    ‖(∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ) / 2)‖ ≤
      Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by
  classical
  have hc0 : 0 < ϑ.conductor := Nat.pos_of_ne_zero ϑ.conductor_ne_zero
  have hcL : ϑ.conductor ≤ L :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) ϑ.conductor_dvd_level
  have hlt : ‖∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ < η * P.card := by
    by_contra hge
    push_neg at hge
    exact hnot ⟨hc0, le_trans (by exact_mod_cast hcL) hLD, ϑ.primitiveCharacter_isPrimitive, hge⟩
  have hphase := ABCarmichaelOmega.p212d_norm_phase θ
  have hnormle : ∀ p : ℕ, ‖ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ ≤ 1 :=
    fun p => DirichletCharacter.norm_le_one _ _
  have hP'sum : ‖∑ p ∈ P', ϑ (p : ZMod L)‖ ≤ η * P.card + (P \ P').card := by
    have h1 : ∀ p ∈ P', ϑ (p : ZMod L) = ϑ.primitiveCharacter (p : ZMod ϑ.conductor) := by
      intro p hp
      have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
        (a := (p : ℤ)) (Nat.isCoprime_iff_coprime.2 (hcop p hp))
      simpa using this.symm
    rw [Finset.sum_congr rfl h1]
    have hs := Finset.sum_sdiff hPP (f := fun p : ℕ => ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
    have h2 : ‖∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ ≤ (P \ P').card := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ P \ P', ‖ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖
          ≤ ∑ p ∈ P \ P', (1 : ℝ) := Finset.sum_le_sum fun p _ => hnormle p
        _ = (P \ P').card := by simp
    have h3 : (∑ p ∈ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor)) =
        (∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor)) -
          ∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor) := by
      rw [← hs]; ring
    rw [h3]
    have h4 := norm_sub_le (∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
      (∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
    linarith
  have hre : ∑ p ∈ P', (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ).re ≤
      η * P.card + (P \ P').card := by
    rw [← Complex.re_sum, ← Finset.sum_mul]
    calc ((∑ p ∈ P', ϑ (p : ZMod L)) * ABCarmichaelOmega.phase θ).re
        ≤ ‖(∑ p ∈ P', ϑ (p : ZMod L)) * ABCarmichaelOmega.phase θ‖ := Complex.re_le_norm _
      _ = ‖∑ p ∈ P', ϑ (p : ZMod L)‖ := by rw [norm_mul, hphase, mul_one]
      _ ≤ _ := hP'sum
  have hS : (P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ) ≤
      ∑ p ∈ P', (1 - (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ).re) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hz : ∀ p ∈ P', ‖ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ‖ = 1 := by
    intro p hp
    rw [norm_mul, hphase, mul_one]
    exact ABCarmichaelOmega.p212d_norm_eq_one ϑ p (hcop p hp)
  have hP := ABCarmichaelOmega.p212d_Pbound P' ρ
    (fun p => ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ) hz
  have hQ : ‖∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ) / 2)‖ ≤ 1 :=
    ABCarmichaelOmega.p212d_Qbound _ (fun j => ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ)
      fun j => by
        rw [norm_mul, hphase, mul_one]
        exact DirichletCharacter.norm_le_one _ _
  have h5 : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ0 (by linarith)
  rw [norm_mul]
  calc _ ≤ Real.exp (-(ρ * (1 - ρ) * ∑ p ∈ P',
          (1 - (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ).re))) * 1 :=
        mul_le_mul hP hQ (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [mul_one]
        exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hS h5])
