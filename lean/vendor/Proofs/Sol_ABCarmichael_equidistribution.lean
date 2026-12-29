/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.equidistribution`, Prove2Me theorem eb38e7d6-c58e-5b87-b2b1-736e3aa34730
  https://prove2.me/theorems/eb38e7d6-c58e-5b87-b2b1-736e3aa34730
Submission 45abbfa8-b7aa-4721-8ecb-bc3817898436 by vincentmele,
  submitted 2026-12-22 21:25 UTC, accepted 2026-12-22 21:26 UTC.
Statement by vincentmele, published 2026-12-22 20:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 21:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_equidistribution`;
  20 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_Pexp {ι : Type*} (I : Finset ι) (ρ : ℝ) (z : ι → ℂ) :
    ∑ B ∈ I.powerset, ((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, z i
      = ∏ i ∈ I, ((ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ)) := by
  classical
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBI : B ⊆ I := Finset.mem_powerset.1 hB
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hBI]
  push_cast
  ring

private lemma p186_Qexp {κ : Type*} (J : Finset κ) (z : κ → ℂ) :
    ∑ K ∈ J.powerset, ((((1 / 2 : ℝ)) ^ J.card : ℝ) : ℂ) * ∏ j ∈ K, z j
      = ∏ j ∈ J, ((1 + z j) / 2) := by
  classical
  have : ∀ j, (1 + z j) / 2 = z j * ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) := by
    intro j; push_cast; ring
  simp_rw [this]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKJ : K ⊆ J := Finset.mem_powerset.1 hK
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hKJ]
  push_cast
  have : ((1 / 2 : ℂ)) ^ J.card = (1 / 2) ^ K.card * (1 / 2) ^ (J.card - K.card) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.card_le_card hKJ)]
  rw [this]; ring

/-- the factor `E ϑ` -/
private noncomputable def p186E {m k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ)
    (ϑ : DirichletCharacter ℂ m) : ℂ :=
  (∏ p ∈ P', ((ρ : ℂ) * ϑ (p : ZMod m) + ((1 - ρ : ℝ) : ℂ))) *
    ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod m)) / 2)

private lemma p186_E_expand {m k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ)
    (ϑ : DirichletCharacter ℂ m) :
    p186E P' qs ρ ϑ = ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
        ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod m) := by
  unfold p186E
  rw [← p186_Pexp P' ρ (fun p => ϑ (p : ZMod m)),
    ← p186_Qexp (Finset.univ : Finset (Fin k)) (fun j => ϑ ((qs j : ℕ) : ZMod m)),
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun K _ => ?_
  have hc : ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod m) =
      (∏ p ∈ B, ϑ (p : ZMod m)) * ∏ j ∈ K, ϑ ((qs j : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, map_mul, Nat.cast_prod, Nat.cast_prod, map_prod, map_prod]
  rw [hc, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

private lemma p186_fourier {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (m : ℕ) [NeZero m]
    (g g' : ℤ) (hgg : ((g * g' : ℤ) : ZMod m) = 1) :
    ((Nat.totient m : ℂ)) * (subsetProductProb P' qs ρ m g : ℂ) =
      ∑ ϑ : DirichletCharacter ℂ m, ϑ ((g' : ℤ) : ZMod m) * p186E P' qs ρ ϑ := by
  have key : ∀ (n : ℕ), (((n : ℕ) : ZMod m) = (g : ZMod m)) ↔
      ((g' : ZMod m) * (n : ZMod m) = 1) := by
    intro n
    have hgg' : (g : ZMod m) * (g' : ZMod m) = 1 := by exact_mod_cast hgg
    constructor
    · intro h; rw [h, mul_comm]; exact hgg'
    · intro h
      calc (n : ZMod m) = (g : ZMod m) * ((g' : ZMod m) * (n : ZMod m)) := by
            rw [← mul_assoc, hgg', one_mul]
        _ = g := by rw [h, mul_one]
  have hsum : ∀ n : ℕ, ∑ ϑ : DirichletCharacter ℂ m, ϑ (g' : ZMod m) * ϑ (n : ZMod m) =
      if ((n : ℕ) : ZMod m) = (g : ZMod m) then (Nat.totient m : ℂ) else 0 := by
    intro n
    have := DirichletCharacter.sum_characters_eq ℂ ((g' : ZMod m) * (n : ZMod m))
    simp only [map_mul] at this
    rw [this]
    simp only [key n]
  have h1 : ∀ (B : Finset ℕ) (K : Finset (Fin k)),
      (Nat.totient m : ℂ) * ((if (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod m) = (g : ZMod m) then
          ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0 : ℝ) : ℂ) =
        ∑ ϑ : DirichletCharacter ℂ m, ϑ (g' : ZMod m) *
          (((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod m)) := by
    intro B K
    have e : ∀ ϑ : DirichletCharacter ℂ m, ϑ (g' : ZMod m) *
          (((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod m)) =
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            (ϑ (g' : ZMod m) * ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod m)) := fun ϑ => by ring
    simp_rw [e]
    rw [← Finset.mul_sum, hsum]
    split_ifs <;> simp [mul_comm]
  have hR : ∑ ϑ : DirichletCharacter ℂ m, ϑ ((g' : ℤ) : ZMod m) * p186E P' qs ρ ϑ =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        ∑ ϑ : DirichletCharacter ℂ m, ϑ (g' : ZMod m) *
          (((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod m)) := by
    simp_rw [p186_E_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm]
  rw [hR]
  unfold subsetProductProb
  simp only [Complex.ofReal_sum, Finset.mul_sum, h1]

private lemma p186_factor (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(ρ : ℂ) * z + ((1 - ρ : ℝ) : ℂ)‖ ≤ Real.exp (-(ρ * (1 - ρ) * (1 - z.re))) := by
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at this; linarith
  have hre : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg z.re]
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

private lemma p186_Pbound {ι : Type*} (I : Finset ι) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (z : ι → ℂ)
    (hz : ∀ i ∈ I, ‖z i‖ = 1) :
    ‖∏ i ∈ I, ((ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ))‖
      ≤ Real.exp (-(ρ * (1 - ρ) * ∑ i ∈ I, (1 - (z i).re))) := by
  rw [norm_prod]
  calc ∏ i ∈ I, ‖(ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ)‖
      ≤ ∏ i ∈ I, Real.exp (-(ρ * (1 - ρ) * (1 - (z i).re))) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => p186_factor ρ h0 h1 _ (hz i hi))
    _ = Real.exp (-(ρ * (1 - ρ) * ∑ i ∈ I, (1 - (z i).re))) := by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

private lemma p186_Qbound {κ : Type*} (J : Finset κ) (z : κ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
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

private lemma p186_norm_eq_one {L : ℕ} (ϑ : DirichletCharacter ℂ L) (p : ℕ) (hp : Nat.Coprime p L) :
    ‖ϑ (p : ZMod L)‖ = 1 := by
  have h : IsUnit (p : ZMod L) := (ZMod.isUnit_iff_coprime p L).2 hp
  have := ϑ.unit_norm_eq_one h.unit
  simpa using this

private lemma p186_P_le_one {L : ℕ} (ϑ : DirichletCharacter ℂ L) (P' : Finset ℕ) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hcop : ∀ p ∈ P', Nat.Coprime p L) :
    ‖∏ p ∈ P', ((ρ : ℂ) * ϑ (p : ZMod L) + ((1 - ρ : ℝ) : ℂ))‖ ≤ 1 := by
  have hz : ∀ p ∈ P', ‖ϑ (p : ZMod L)‖ = 1 := fun p hp => p186_norm_eq_one ϑ p (hcop p hp)
  refine (p186_Pbound P' ρ h0 h1 (fun p => ϑ (p : ZMod L)) hz).trans ?_
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ∑ p ∈ P', (1 - (ϑ (p : ZMod L)).re) :=
    Finset.sum_nonneg fun p hp => by
      have := Complex.re_le_norm (ϑ (p : ZMod L)); rw [hz p hp] at this; linarith
  have h5 : 0 ≤ ρ * (1 - ρ) := mul_nonneg h0 (by linarith)
  nlinarith

private lemma p186_bound_b {L k : ℕ} [NeZero L] (P P' : Finset ℕ) (qs : Fin k → ℕ) (ρ D η : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hPP : P' ⊆ P)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (hcopq : ∀ j, Nat.Coprime (qs j) L)
    (hLD : (L : ℝ) ≤ D)
    (hlog : Real.log (8 * D) ≤ ρ * (1 - ρ) *
      ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))
    (ϑ : DirichletCharacter ℂ L)
    (hnot : (⟨ϑ.conductor, ϑ.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ∉
      exceptionalChars P D η) :
    ‖p186E P' qs ρ ϑ‖ ≤ 1 / (8 * D) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hD0 : 0 < D := by linarith
  have hc0 : 0 < ϑ.conductor := Nat.pos_of_ne_zero ϑ.conductor_ne_zero
  have hcL : ϑ.conductor ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) ϑ.conductor_dvd_level
  have hlt : ‖∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ < η * P.card := by
    by_contra hge
    push_neg at hge
    exact hnot ⟨hc0, le_trans (by exact_mod_cast hcL) hLD, ϑ.primitiveCharacter_isPrimitive, hge⟩
  have hnormle : ∀ p : ℕ, ‖ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ ≤ 1 :=
    fun p => DirichletCharacter.norm_le_one _ _
  have hre : ∑ p ∈ P', (ϑ (p : ZMod L)).re < η * P.card + (P \ P').card := by
    have h1 : ∀ p ∈ P', ϑ (p : ZMod L) = ϑ.primitiveCharacter (p : ZMod ϑ.conductor) := by
      intro p hp
      have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
        (a := (p : ℤ)) (Nat.isCoprime_iff_coprime.2 (hcop p hp))
      simpa using this.symm
    rw [Finset.sum_congr rfl fun p hp => by rw [h1 p hp]]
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
    rw [← Complex.re_sum, h3, Complex.sub_re]
    have h4 := Complex.abs_re_le_norm (∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
    have h5 := Complex.abs_re_le_norm (∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
    have h6 := neg_abs_le (∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor)).re
    have h7 := le_abs_self (∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor)).re
    linarith
  have hS : (P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ) <
      ∑ p ∈ P', (1 - (ϑ (p : ZMod L)).re) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have h5 : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ0.le (by linarith)
  have hP := p186_Pbound P' ρ hρ0.le (by linarith) (fun p => ϑ (p : ZMod L))
    (fun p hp => p186_norm_eq_one ϑ p (hcop p hp))
  have hQ : ‖∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L)) / 2)‖ ≤ 1 :=
    p186_Qbound _ _ fun j => DirichletCharacter.norm_le_one _ _
  have hexp : Real.exp (-(ρ * (1 - ρ) * ∑ p ∈ P', (1 - (ϑ (p : ZMod L)).re))) ≤ 1 / (8 * D) := by
    have h8 : 0 < 8 * D := by linarith
    have : -(ρ * (1 - ρ) * ∑ p ∈ P', (1 - (ϑ (p : ZMod L)).re)) ≤ -Real.log (8 * D) := by
      have := mul_le_mul_of_nonneg_left hS.le h5
      linarith
    calc _ ≤ Real.exp (-Real.log (8 * D)) := Real.exp_le_exp.2 this
      _ = 1 / (8 * D) := by rw [Real.exp_neg, Real.exp_log h8, one_div]
  unfold p186E
  rw [norm_mul]
  calc ‖∏ p ∈ P', ((ρ : ℂ) * ϑ (p : ZMod L) + ((1 - ρ : ℝ) : ℂ))‖ *
        ‖∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L)) / 2)‖
      ≤ 1 / (8 * D) * 1 :=
        mul_le_mul (hP.trans hexp) hQ (norm_nonneg _) (by positivity)
    _ = 1 / (8 * D) := mul_one _

private lemma p186_bound_c {L k : ℕ} [NeZero L] (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (hcopq : ∀ j, Nat.Coprime (qs j) L)
    (ϑ : DirichletCharacter ℂ L) :
    ‖p186E P' qs ρ ϑ‖ ≤
      ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2‖ := by
  have h1 : ∀ j, ϑ ((qs j : ℕ) : ZMod L) = ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) := by
    intro j
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
      (a := ((qs j : ℕ) : ℤ)) (Nat.isCoprime_iff_coprime.2 (hcopq j))
    simpa using this.symm
  unfold p186E
  rw [norm_mul]
  have e : ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L)) / 2) =
      ∏ j, ((1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2) :=
    Finset.prod_congr rfl fun j _ => by rw [h1 j]
  have hq : ‖∏ j, ((1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2)‖ =
      ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2‖ := norm_prod _ _
  rw [e, hq]
  calc _ ≤ 1 * ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2‖ :=
        mul_le_mul_of_nonneg_right (p186_P_le_one ϑ P' ρ hρ0.le (by linarith) hcop)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := one_mul _

private lemma p186_sigma_inj {L : ℕ} [NeZero L] (ϑ₁ ϑ₂ : DirichletCharacter ℂ L)
    (h : (⟨ϑ₁.conductor, ϑ₁.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) =
      ⟨ϑ₂.conductor, ϑ₂.primitiveCharacter⟩) : ϑ₁ = ϑ₂ := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have gen : ∀ (a b : ℕ) (ψ₁ : DirichletCharacter ℂ a) (ψ₂ : DirichletCharacter ℂ b)
      (h₁ : a ∣ L) (h₂ : b ∣ L), a = b → HEq ψ₁ ψ₂ →
      DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
    intro a b ψ₁ ψ₂ h₁ h₂ hab hψ
    subst hab
    cases hψ
    rfl
  calc ϑ₁ = DirichletCharacter.changeLevel ϑ₁.conductor_dvd_level ϑ₁.primitiveCharacter :=
        (DirichletCharacter.changeLevel_primitiveCharacter ϑ₁).symm
    _ = DirichletCharacter.changeLevel ϑ₂.conductor_dvd_level ϑ₂.primitiveCharacter :=
        gen _ _ _ _ _ _ h1 h2
    _ = ϑ₂ := DirichletCharacter.changeLevel_primitiveCharacter ϑ₂

private lemma p186_exc_finite (P : Finset ℕ) (D η : ℝ) : (exceptionalChars P D η).Finite := by
  have hsub : exceptionalChars P D η ⊆ ⋃ f ∈ ((Finset.Icc 1 ⌊D⌋₊ : Finset ℕ) : Set ℕ),
      Set.range (Sigma.mk f : DirichletCharacter ℂ f → Σ f : ℕ, DirichletCharacter ℂ f) := by
    intro x hx
    obtain ⟨h1, h2, -, -⟩ := hx
    simp only [Set.mem_iUnion]
    refine ⟨x.1, ?_, x.2, rfl⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h1, Nat.le_floor h2⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun f hf => ?_
  haveI : NeZero f := ⟨by simp at hf; omega⟩
  exact Set.finite_range _

private lemma p186_caseC {L k : ℕ} [NeZero L] (k₀ : ℕ) (P : Finset ℕ) (qs : Fin k → ℕ) (D η T : ℝ)
    (hT : ∑ᶠ x ∈ {x : Σ f : ℕ, DirichletCharacter ℂ f | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1)) / 2‖ ≤ T)
    (C : Finset (DirichletCharacter ℂ L))
    (hC : ∀ ϑ ∈ C, (⟨ϑ.conductor, ϑ.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ∈
      exceptionalChars P D η ∧ ¬ ϑ.conductor ∣ k₀) :
    ∑ ϑ ∈ C, ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2‖ ≤ T := by
  classical
  set X : Set (Σ f : ℕ, DirichletCharacter ℂ f) :=
    {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀} with hXdef
  have hX : X.Finite := (p186_exc_finite P D η).subset fun x hx => hx.1
  set F : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ :=
    fun x => ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1)) / 2‖ with hF
  have hFnn : ∀ x, 0 ≤ F x := fun x => Finset.prod_nonneg fun _ _ => norm_nonneg _
  let xm : DirichletCharacter ℂ L → (Σ f : ℕ, DirichletCharacter ℂ f) :=
    fun ϑ => ⟨ϑ.conductor, ϑ.primitiveCharacter⟩
  have hinj : ∀ a ∈ C, ∀ b ∈ C, xm a = xm b → a = b := fun a _ b _ h => p186_sigma_inj a b h
  have e1 : ∑ ϑ ∈ C, ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2‖ =
      ∑ x ∈ C.image xm, F x := by
    rw [Finset.sum_image hinj]
  rw [e1]
  have hsub : C.image xm ⊆ hX.toFinset := by
    intro x hx
    obtain ⟨ϑ, hϑ, rfl⟩ := Finset.mem_image.1 hx
    exact hX.mem_toFinset.2 (hC ϑ hϑ)
  calc ∑ x ∈ C.image xm, F x ≤ ∑ x ∈ hX.toFinset, F x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hFnn x
    _ = ∑ᶠ x ∈ X, F x := (finsum_mem_eq_finite_toFinset_sum F hX).symm
    _ ≤ T := hT

private lemma p186_inv_cast (L d : ℕ) (hdL : d ∣ L) (g u v : ℤ) (huv : u * g + v * L = 1) :
    ((g * u : ℤ) : ZMod d) = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod d) huv
  push_cast at h
  have hL : ((L : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff L d).2 hdL
  rw [hL, mul_zero, add_zero] at h
  push_cast
  rw [mul_comm]; exact h

private lemma p186_caseA {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L k₀ d : ℕ) [NeZero L]
    [NeZero d] (hdL : d ∣ L) (hdk : ∀ c, c ∣ L → (c ∣ k₀ ↔ c ∣ d)) (g g' : ℤ)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (hcopq : ∀ j, Nat.Coprime (qs j) L)
    (hg' : IsCoprime g' (L : ℤ)) (hgg : ((g * g' : ℤ) : ZMod d) = 1) :
    ∑ ϑ ∈ Finset.univ.filter (fun ϑ : DirichletCharacter ℂ L => ϑ.conductor ∣ k₀),
        ϑ ((g' : ℤ) : ZMod L) * p186E P' qs ρ ϑ
      = (Nat.totient d : ℂ) * (subsetProductProb P' qs ρ d g : ℂ) := by
  have hfilter : Finset.univ.filter (fun ϑ : DirichletCharacter ℂ L => ϑ.conductor ∣ k₀) =
      Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdL) := by
    ext ϑ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have h1 : ϑ.conductor ∣ d := (hdk _ ϑ.conductor_dvd_level).1 h
      have h2 : d ∈ ϑ.conductorSet := (ϑ.mem_conductorSet_iff_conductor_dvd hdL).2 h1
      obtain ⟨_, ψ, hψ⟩ := h2
      exact ⟨ψ, hψ.symm⟩
    · rintro ⟨ψ, rfl⟩
      rw [DirichletCharacter.conductor_changeLevel ψ hdL]
      exact (hdk _ (ψ.conductor_dvd_level.trans hdL)).2 ψ.conductor_dvd_level
  rw [hfilter, Finset.sum_image (fun a _ b _ h => DirichletCharacter.changeLevel_injective hdL h),
    p186_fourier P' qs ρ d g g' hgg]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hp : ∀ n : ℕ, Nat.Coprime n L →
      (DirichletCharacter.changeLevel hdL ψ) ((n : ℕ) : ZMod L) = ψ ((n : ℕ) : ZMod d) := by
    intro n hn
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdL (a := (n : ℤ))
      (by exact_mod_cast Nat.isCoprime_iff_coprime.2 hn)
    simpa using this
  have e1 : ∏ p ∈ P', ((ρ : ℂ) * (DirichletCharacter.changeLevel hdL ψ) (p : ZMod L) +
        ((1 - ρ : ℝ) : ℂ)) = ∏ p ∈ P', ((ρ : ℂ) * ψ (p : ZMod d) + ((1 - ρ : ℝ) : ℂ)) :=
    Finset.prod_congr rfl fun p hp' => by rw [hp p (hcop p hp')]
  have e2 : ∏ j, ((1 + (DirichletCharacter.changeLevel hdL ψ) ((qs j : ℕ) : ZMod L)) / 2) =
      ∏ j, ((1 + ψ ((qs j : ℕ) : ZMod d)) / 2) :=
    Finset.prod_congr rfl fun j _ => by rw [hp _ (hcopq j)]
  have e3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdL hg'
  unfold p186E
  rw [e1, e2, e3]

private lemma p186_prob_one {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (g : ℤ) :
    subsetProductProb P' qs ρ 1 g = 1 := by
  unfold subsetProductProb
  have hc : ∀ (B : Finset ℕ) (K : Finset (Fin k)),
      ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod 1) = (g : ZMod 1)) :=
    fun _ _ => Subsingleton.elim _ _
  simp only [hc, if_true]
  have h2 : ∀ B : Finset ℕ, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
      ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k =
        ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) := by
    intro B
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card)) * this
  simp_rw [h2]
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

private theorem p186_core {k : ℕ} (k₀ : ℕ) (P P' : Finset ℕ) (qs : Fin k → ℕ) (D η ρ : ℝ)
    (hfin : ∑ᶠ x ∈ {x : Σ f : ℕ, DirichletCharacter ℂ f | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1)) / 2‖ ≤ 1 / 8)
    (L : ℕ) [NeZero L] (hLD : (L : ℝ) ≤ D) (hPP : P' ⊆ P) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (hcopq : ∀ j, Nat.Coprime (qs j) L)
    (hlog : Real.log (8 * D) ≤ ρ * (1 - ρ) *
      ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))
    (g : ℤ) (hg : IsCoprime g (L : ℤ)) :
    |subsetProductProb P' qs ρ L g -
        (Nat.totient (Nat.gcd L k₀) : ℝ) / (Nat.totient L : ℝ) *
          subsetProductProb P' qs ρ (Nat.gcd L k₀) g| ≤ 1 / (4 * (Nat.totient L : ℝ)) := by
  classical
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  haveI hd0 : NeZero (Nat.gcd L k₀) := ⟨(Nat.gcd_pos_of_pos_left _ hL0).ne'⟩
  obtain ⟨u, v, huv⟩ := hg
  have hg'cop : IsCoprime u (L : ℤ) := ⟨g, v, by linarith⟩
  have hgg : ((g * u : ℤ) : ZMod L) = 1 := p186_inv_cast L L dvd_rfl g u v huv
  have hdL : Nat.gcd L k₀ ∣ L := Nat.gcd_dvd_left _ _
  have hgg_d : ((g * u : ℤ) : ZMod (Nat.gcd L k₀)) = 1 := p186_inv_cast L _ hdL g u v huv
  have hdk : ∀ c, c ∣ L → (c ∣ k₀ ↔ c ∣ Nat.gcd L k₀) := by
    intro c hc
    rw [Nat.dvd_gcd_iff]; exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  have hF := p186_fourier P' qs ρ L g u hgg
  set S : DirichletCharacter ℂ L → ℂ := fun ϑ => ϑ ((u : ℤ) : ZMod L) * p186E P' qs ρ ϑ with hS
  let xm : DirichletCharacter ℂ L → (Σ f : ℕ, DirichletCharacter ℂ f) :=
    fun ϑ => ⟨ϑ.conductor, ϑ.primitiveCharacter⟩
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ L))
    (fun ϑ => ϑ.conductor ∣ k₀) S
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun ϑ : DirichletCharacter ℂ L => ¬ ϑ.conductor ∣ k₀))
    (fun ϑ => xm ϑ ∈ exceptionalChars P D η) S
  have hA := p186_caseA P' qs ρ L k₀ (Nat.gcd L k₀) hdL hdk g u hcop hcopq hg'cop hgg_d
  have hD0 : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL0
    linarith
  -- card bound
  have hcard : ∀ T : Finset (DirichletCharacter ℂ L), (T.card : ℝ) ≤ (Nat.totient L : ℝ) := by
    intro T
    have h1 : T.card ≤ Fintype.card (DirichletCharacter ℂ L) := Finset.card_le_univ T
    have h2 : Fintype.card (DirichletCharacter ℂ L) = Nat.totient L := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
    exact_mod_cast h1.trans h2.le
  have hphiD : (Nat.totient L : ℝ) ≤ D :=
    (by exact_mod_cast Nat.totient_le L : (Nat.totient L : ℝ) ≤ L).trans hLD
  have hphipos : (0 : ℝ) < Nat.totient L := by exact_mod_cast Nat.totient_pos.2 hL0
  have hSnorm : ∀ ϑ : DirichletCharacter ℂ L, ‖S ϑ‖ ≤ ‖p186E P' qs ρ ϑ‖ := by
    intro ϑ
    have : ‖ϑ ((u : ℤ) : ZMod L)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    simp only [hS, norm_mul]
    calc _ ≤ 1 * ‖p186E P' qs ρ ϑ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := one_mul _
  -- (b)
  set Bb := (Finset.univ.filter (fun ϑ : DirichletCharacter ℂ L => ¬ ϑ.conductor ∣ k₀)).filter
    (fun ϑ => ¬ xm ϑ ∈ exceptionalChars P D η) with hBb
  set Cc := (Finset.univ.filter (fun ϑ : DirichletCharacter ℂ L => ¬ ϑ.conductor ∣ k₀)).filter
    (fun ϑ => xm ϑ ∈ exceptionalChars P D η) with hCc
  have hb : ‖∑ ϑ ∈ Bb, S ϑ‖ ≤ 1 / 8 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ϑ ∈ Bb, ‖S ϑ‖ ≤ ∑ ϑ ∈ Bb, 1 / (8 * D) :=
          Finset.sum_le_sum fun ϑ hϑ => (hSnorm ϑ).trans
            (p186_bound_b P P' qs ρ D η hρ0 hρ1 hPP hcop hcopq hLD hlog ϑ
              (Finset.mem_filter.1 hϑ).2)
      _ = Bb.card * (1 / (8 * D)) := by simp
      _ ≤ (Nat.totient L : ℝ) * (1 / (8 * D)) :=
          mul_le_mul_of_nonneg_right (hcard Bb) (by positivity)
      _ ≤ D * (1 / (8 * D)) :=
          mul_le_mul_of_nonneg_right hphiD (by positivity)
      _ = 1 / 8 := by field_simp
  have hc : ‖∑ ϑ ∈ Cc, S ϑ‖ ≤ 1 / 8 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ϑ ∈ Cc, ‖S ϑ‖
        ≤ ∑ ϑ ∈ Cc, ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor)) / 2‖ :=
          Finset.sum_le_sum fun ϑ _ => (hSnorm ϑ).trans
            (p186_bound_c P' qs ρ hρ0 hρ1 hcop hcopq ϑ)
      _ ≤ 1 / 8 := p186_caseC k₀ P qs D η (1 / 8) hfin Cc fun ϑ hϑ => by
          have := Finset.mem_filter.1 hϑ
          exact ⟨this.2, (Finset.mem_filter.1 this.1).2⟩
  -- assembly
  have hsum : (Nat.totient L : ℂ) * (subsetProductProb P' qs ρ L g : ℂ) =
      (Nat.totient (Nat.gcd L k₀) : ℂ) * (subsetProductProb P' qs ρ (Nat.gcd L k₀) g : ℂ) +
        ∑ ϑ ∈ Cc, S ϑ + ∑ ϑ ∈ Bb, S ϑ := by
    rw [hF, ← hA, ← h1, ← h2]
    ring
  have hdiffC : (((Nat.totient L : ℝ) * subsetProductProb P' qs ρ L g -
      (Nat.totient (Nat.gcd L k₀) : ℝ) * subsetProductProb P' qs ρ (Nat.gcd L k₀) g : ℝ) : ℂ) =
      ∑ ϑ ∈ Cc, S ϑ + ∑ ϑ ∈ Bb, S ϑ := by
    push_cast
    rw [hsum]; ring
  have hreal : |(Nat.totient L : ℝ) * subsetProductProb P' qs ρ L g -
      (Nat.totient (Nat.gcd L k₀) : ℝ) * subsetProductProb P' qs ρ (Nat.gcd L k₀) g| ≤ 1 / 4 := by
    have := congrArg (fun z : ℂ => ‖z‖) hdiffC
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    refine (norm_add_le _ _).trans ?_
    linarith
  have e : subsetProductProb P' qs ρ L g -
        (Nat.totient (Nat.gcd L k₀) : ℝ) / (Nat.totient L : ℝ) *
          subsetProductProb P' qs ρ (Nat.gcd L k₀) g =
      ((Nat.totient L : ℝ) * subsetProductProb P' qs ρ L g -
      (Nat.totient (Nat.gcd L k₀) : ℝ) * subsetProductProb P' qs ρ (Nat.gcd L k₀) g) /
        (Nat.totient L : ℝ) := by
    field_simp
  rw [e, abs_div, abs_of_pos hphipos, div_le_div_iff₀ hphipos (by positivity)]
  nlinarith

private theorem p186_main (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    3 / 2 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ qs : Fin k → ℕ, Function.Injective qs →
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) →
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) →
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1)) / 2‖ ≤
        3 / 2 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k →
    ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
    ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
    (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
    Real.log (8 * D) ≤ ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)) →
    ∀ g : ℤ, IsCoprime g (L' : ℤ) →
      |subsetProductProb P' qs ρ L' g -
          (Nat.totient (Nat.gcd L' k₀) : ℝ) / (Nat.totient L' : ℝ) *
            subsetProductProb P' qs ρ (Nat.gcd L' k₀) g| ≤ 1 / (4 * (Nat.totient L' : ℝ)) ∧
      (Nat.gcd L' k₀ = 1 →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g ∧
        subsetProductProb P' qs ρ L' g ≤ 5 / (4 * (Nat.totient L' : ℝ))) := by
  refine ⟨1, 0, le_rfl, ?_⟩
  intro X _ k₀ _ A _ _ P _ D η _ _ _ _ k _ _ rel _ _ h44 qs _ _ _ hfin L' hL' hLD P' hPP _ ρ hρ0 hρ1
    hcop hcopq hlog g hg
  haveI : NeZero L' := ⟨by omega⟩
  have hfin' := hfin.trans h44
  have hmain := p186_core k₀ P P' qs D η ρ hfin' L' hLD hPP hρ0 hρ1 hcop hcopq hlog g hg
  refine ⟨hmain, fun h1 => ?_⟩
  have hφ : (0 : ℝ) < Nat.totient L' := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hm' := hmain
  rw [h1, Nat.totient_one, p186_prob_one] at hm'
  simp only [Nat.cast_one, mul_one] at hm'
  obtain ⟨hl, hu⟩ := abs_le.1 hm'
  have e1 : 3 / (4 * (Nat.totient L' : ℝ)) =
      1 / (Nat.totient L' : ℝ) - 1 / (4 * (Nat.totient L' : ℝ)) := by field_simp; ring
  have e2 : 5 / (4 * (Nat.totient L' : ℝ)) =
      1 / (Nat.totient L' : ℝ) + 1 / (4 * (Nat.totient L' : ℝ)) := by field_simp; ring
  constructor <;> linarith

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_equidistribution (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, ABCarmichael.IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        ABCarmichael.IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | ABCarmichael.IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    3 / 2 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ qs : Fin k → ℕ, Function.Injective qs →
      (∀ j, ABCarmichael.IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) →
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) →
      ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1)) / 2‖ ≤
        3 / 2 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k →
    ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
    ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
    (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
    Real.log (8 * D) ≤ ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)) →
    ∀ g : ℤ, IsCoprime g (L' : ℤ) →
      |ABCarmichael.subsetProductProb P' qs ρ L' g -
          (Nat.totient (Nat.gcd L' k₀) : ℝ) / (Nat.totient L' : ℝ) *
            ABCarmichael.subsetProductProb P' qs ρ (Nat.gcd L' k₀) g| ≤ 1 / (4 * (Nat.totient L' : ℝ)) ∧
      (Nat.gcd L' k₀ = 1 →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ ABCarmichael.subsetProductProb P' qs ρ L' g ∧
        ABCarmichael.subsetProductProb P' qs ρ L' g ≤ 5 / (4 * (Nat.totient L' : ℝ))) :=
  ABCarmichael.p186_main hGRH
