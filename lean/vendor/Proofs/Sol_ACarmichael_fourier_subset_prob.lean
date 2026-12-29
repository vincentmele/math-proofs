/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.fourier_subset_prob`, Prove2Me theorem 434d8fe2-29c0-556e-aeb5-d59598136f9d
  https://prove2.me/theorems/434d8fe2-29c0-556e-aeb5-d59598136f9d
Submission 0275f3c7-32ae-4216-b169-90f43742f93f by vincentmele,
  submitted 2026-12-22 15:45 UTC, accepted 2026-12-22 15:46 UTC.
Statement by vincentmele, published 2026-12-22 15:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 15:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_fourier_subset_prob`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

private noncomputable def fspCharEquiv (G : Type*) [CommGroup G] : (G →* ℂ) ≃ AddChar (Additive G) ℂ where
  toFun χ :=
    { toFun := fun a => χ a.toMul
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro a b; simp }
  invFun ψ :=
    { toFun := fun g => ψ (Additive.ofMul g)
      map_one' := by simpa using ψ.map_zero_eq_one
      map_mul' := by intro a b; simpa using ψ.map_add_eq_mul (Additive.ofMul a) (Additive.ofMul b) }
  left_inv χ := by ext g; rfl
  right_inv ψ := by ext a; rfl

private lemma fsp_orth {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Fintype (G →* ℂ)] (g : G) :
    ∑ χ : G →* ℂ, χ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  have h := AddChar.sum_apply_eq_ite (α := Additive G) (Additive.ofMul g)
  have h2 : ∑ χ : G →* ℂ, χ g = ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul g) :=
    Equiv.sum_comp (fspCharEquiv G) (fun ψ => ψ (Additive.ofMul g))
  rw [h2, h]
  simp

private lemma fsp_card {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Fintype (G →* ℂ)] :
    Fintype.card (G →* ℂ) = Fintype.card G := by
  rw [Fintype.card_congr (fspCharEquiv G), AddChar.card_eq]
  exact Fintype.card_congr Additive.toMul


private lemma fsp_factor (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(ρ : ℂ) * z + ((1 - ρ : ℝ) : ℂ)‖ ≤ Real.exp (-(ρ * (1 - z.re)) / 2) := by
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at this; linarith
  have hre : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg z.re]
  have hsq : ‖(ρ : ℂ) * z + ((1 - ρ : ℝ) : ℂ)‖ ^ 2 ≤ Real.exp (-(ρ * (1 - z.re)) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, ← Real.exp_add]
    have h3 : -(ρ * (1 - z.re)) / 2 + -(ρ * (1 - z.re)) / 2 = -(ρ * (1 - z.re)) := by ring
    rw [h3]
    have h4 := Real.add_one_le_exp (-(ρ * (1 - z.re)))
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    have h5 : 0 ≤ ρ * (1 - z.re) := mul_nonneg h0 (by linarith)
    nlinarith [mul_nonneg h5 (show 0 ≤ 1 - 2 * ρ by linarith), sq_nonneg ρ, mul_nonneg h0 h0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by norm_num)).1 hsq


private lemma fsp_Pexp {ι : Type*} (I : Finset ι) (ρ : ℝ) (z : ι → ℂ) :
    ∑ B ∈ I.powerset, ((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, z i
      = ∏ i ∈ I, ((ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ)) := by
  classical
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBI : B ⊆ I := Finset.mem_powerset.1 hB
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hBI]
  push_cast
  ring

private lemma fsp_Qexp {κ : Type*} (J : Finset κ) (z : κ → ℂ) :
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

private lemma fsp_Pbound {ι : Type*} (I : Finset ι) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) :
    ‖∏ i ∈ I, ((ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ))‖
      ≤ Real.exp (-(ρ / 2) * ∑ i ∈ I, (1 - (z i).re)) := by
  rw [norm_prod]
  calc ∏ i ∈ I, ‖(ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ)‖
      ≤ ∏ i ∈ I, Real.exp (-(ρ * (1 - (z i).re)) / 2) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => fsp_factor ρ h0 h1 _ (hz i))
    _ = Real.exp (-(ρ / 2) * ∑ i ∈ I, (1 - (z i).re)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring


private lemma fsp_rep {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Fintype (G →* ℂ)]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (ρ : ℝ) :
    ((∑ B ∈ I.powerset, ∑ K ∈ J.powerset,
        (if (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1 then
          ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) * (1 / 2 : ℝ) ^ J.card
         else 0) : ℝ) : ℂ)
      = (1 / (Fintype.card G : ℂ)) * ∑ χ : G →* ℂ,
          (∏ i ∈ I, ((ρ : ℂ) * χ (g i) + ((1 - ρ : ℝ) : ℂ))) * ∏ j ∈ J, ((1 + χ (h j)) / 2) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hterm : ∀ B ∈ I.powerset, ∀ K ∈ J.powerset,
      (((if (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1 then
          ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) * (1 / 2 : ℝ) ^ J.card
         else 0 : ℝ)) : ℂ)
      = (1 / (Fintype.card G : ℂ)) * ∑ χ : G →* ℂ,
          (((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, χ (g i)) *
          ((((1 / 2 : ℝ) ^ J.card : ℝ) : ℂ) * ∏ j ∈ K, χ (h j)) := by
    intro B _ K _
    have ho := fsp_orth ((∏ i ∈ B, g i) * (∏ j ∈ K, h j))
    simp only [map_mul, map_prod] at ho
    have : ∑ χ : G →* ℂ, (((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, χ (g i)) *
          ((((1 / 2 : ℝ) ^ J.card : ℝ) : ℂ) * ∏ j ∈ K, χ (h j))
        = ((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ J.card : ℝ) : ℂ) *
          ∑ χ : G →* ℂ, ((∏ i ∈ B, χ (g i)) * ∏ j ∈ K, χ (h j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [this, ho]
    by_cases hc : (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1
    · simp only [hc, if_true]; push_cast; field_simp
    · simp [hc]
  simp only [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun K hK => hterm B hB K hK]
  simp_rw [← Finset.mul_sum]
  congr 1
  have : ∀ B ∈ I.powerset, ∑ K ∈ J.powerset, ∑ χ : G →* ℂ,
          (((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, χ (g i)) *
          ((((1 / 2 : ℝ) ^ J.card : ℝ) : ℂ) * ∏ j ∈ K, χ (h j)) =
        ∑ χ : G →* ℂ, ∑ K ∈ J.powerset,
          (((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, χ (g i)) *
          ((((1 / 2 : ℝ) ^ J.card : ℝ) : ℂ) * ∏ j ∈ K, χ (h j)) := fun B _ => Finset.sum_comm
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.sum_mul_sum, fsp_Pexp, fsp_Qexp]


theorem _root_.P2MRelease.sol_ACarmichael_fourier_subset_prob {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (m : ℕ) (c : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ I.card) (hc : 0 < c)
    (hbig : 8 * (Fintype.card G : ℝ) ≤ Real.exp (c * m / 2))
    (T : Finset (G →* ℂ))
    (hT : ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ ≤ 1 / 8)
    (hchar : ∀ χ : G →* ℂ, χ ≠ 1 →
      χ ∈ T ∨ c * I.card ≤ ∑ i ∈ I, (1 - (χ (g i)).re)) :
    3 / (4 * (Fintype.card G : ℝ)) ≤
      ∑ B ∈ I.powerset, ∑ K ∈ J.powerset,
        (if (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1 then
          ((m : ℝ) / I.card) ^ B.card * (1 - (m : ℝ) / I.card) ^ (I.card - B.card)
            * (1 / 2 : ℝ) ^ J.card
         else 0) := by
  classical
  letI : Fintype (G →* ℂ) := Fintype.ofEquiv _ (fspCharEquiv G).symm
  have hn0 : 0 < I.card := by omega
  have hnR : (0 : ℝ) < I.card := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2mR : 2 * (m : ℝ) ≤ I.card := by exact_mod_cast h2m
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set ρ : ℝ := (m : ℝ) / I.card with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by rw [hρ, div_le_iff₀ hnR]; linarith
  have hρn : ρ * I.card = m := by rw [hρ]; field_simp
  have hrep := fsp_rep I J g h ρ
  obtain ⟨E, hE⟩ : ∃ E : (G →* ℂ) → ℂ, E = fun χ =>
      (∏ i ∈ I, ((ρ : ℂ) * χ (g i) + ((1 - ρ : ℝ) : ℂ))) * ∏ j ∈ J, ((1 + χ (h j)) / 2) :=
    ⟨_, rfl⟩
  rw [← hE] at hrep
  have hc1 : (1 / (Fintype.card G : ℂ)) = ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hRe := congrArg Complex.re hrep
  rw [hc1, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at hRe
  have hE1 : E 1 = 1 := by
    rw [hE]
    have : ((ρ : ℂ) * 1 + ((1 - ρ : ℝ) : ℂ)) = 1 := by push_cast; ring
    simp [this]
  have hn1 : ∀ (χ : G →* ℂ) (x : G), ‖χ x‖ = 1 := by
    intro χ x
    refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G) ?_ Fintype.card_ne_zero
    rw [← map_pow, pow_card_eq_one, map_one]
  have hP1 : ∀ χ : G →* ℂ, ‖∏ i ∈ I, ((ρ : ℂ) * χ (g i) + ((1 - ρ : ℝ) : ℂ))‖ ≤ 1 := by
    intro χ
    refine (fsp_Pbound I ρ hρ0 hρ1 (fun i => χ (g i)) (fun i => hn1 χ _)).trans ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ i ∈ I, (1 - (χ (g i)).re) :=
      Finset.sum_nonneg fun i _ => by
        have := Complex.re_le_norm (χ (g i)); rw [hn1] at this; linarith
    nlinarith
  have hQ1 : ∀ χ : G →* ℂ, ‖∏ j ∈ J, ((1 + χ (h j)) / 2)‖ ≤ 1 := by
    intro χ
    rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have h3 := norm_add_le (1 : ℂ) (χ (h j))
    rw [hn1] at h3
    rw [h2, div_le_one (by norm_num)]
    simpa [one_add_one_eq_two] using h3
  set e : ℝ := Real.exp (-(c * m / 2)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he8 : (Fintype.card G : ℝ) * e ≤ 1 / 8 := by
    have h1 : e * (8 * (Fintype.card G : ℝ)) ≤ 1 := by
      rw [he, Real.exp_neg]
      calc (Real.exp (c * m / 2))⁻¹ * (8 * (Fintype.card G : ℝ))
          ≤ (Real.exp (c * m / 2))⁻¹ * Real.exp (c * m / 2) :=
            mul_le_mul_of_nonneg_left hbig (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    nlinarith
  have hb : ∀ χ : G →* ℂ, χ ≠ 1 →
      ‖E χ‖ ≤ (if χ ∈ T then ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ else 0) + e := by
    intro χ hne
    rw [hE]
    simp only
    rw [norm_mul]
    by_cases hTχ : χ ∈ T
    · rw [if_pos hTχ]
      have : ‖∏ j ∈ J, ((1 + χ (h j)) / 2)‖ = ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ := norm_prod _ _
      rw [this]
      have h0 : 0 ≤ ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      nlinarith [hP1 χ]
    · rw [if_neg hTχ, zero_add]
      have hS := (hchar χ hne).resolve_left hTχ
      have hPb := fsp_Pbound I ρ hρ0 hρ1 (fun i => χ (g i)) (fun i => hn1 χ _)
      have hexp : -(ρ / 2) * ∑ i ∈ I, (1 - (χ (g i)).re) ≤ -(c * m / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hS (show 0 ≤ ρ / 2 by positivity)
        have h2 : ρ / 2 * (c * I.card) = c * m / 2 := by
          rw [show ρ / 2 * (c * I.card) = c * (ρ * I.card) / 2 by ring, hρn]
        linarith
      have hPe : ‖∏ i ∈ I, ((ρ : ℂ) * χ (g i) + ((1 - ρ : ℝ) : ℂ))‖ ≤ e :=
        hPb.trans (Real.exp_le_exp.2 hexp)
      have := hQ1 χ
      have h0 := norm_nonneg (∏ j ∈ J, ((1 + χ (h j)) / 2))
      nlinarith [norm_nonneg (∏ i ∈ I, ((ρ : ℂ) * χ (g i) + ((1 - ρ : ℝ) : ℂ)))]
  -- sum of norms away from 1
  have hsumb : ∑ χ ∈ (Finset.univ : Finset (G →* ℂ)).erase 1, ‖E χ‖ ≤ 1 / 4 := by
    have h1 : ∑ χ ∈ (Finset.univ : Finset (G →* ℂ)).erase 1, ‖E χ‖ ≤
        ∑ χ ∈ (Finset.univ : Finset (G →* ℂ)).erase 1,
          ((if χ ∈ T then ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ else 0) + e) :=
      Finset.sum_le_sum fun χ hχ => hb χ (Finset.ne_of_mem_erase hχ)
    have h2 : ∑ χ ∈ (Finset.univ : Finset (G →* ℂ)).erase 1,
          ((if χ ∈ T then ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ else 0) + e) ≤
        ∑ χ : G →* ℂ, ((if χ ∈ T then ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ else 0) + e) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun χ _ _ => by
        have : 0 ≤ ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
        split_ifs <;> linarith
    have h3 : ∑ χ : G →* ℂ, ((if χ ∈ T then ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ else 0) + e) =
        ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ + (Fintype.card G : ℝ) * e := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.card_univ, fsp_card, nsmul_eq_mul]
    linarith
  have hsumre : 3 / 4 ≤ ∑ χ : G →* ℂ, (E χ).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G →* ℂ)), hE1]
    have : -∑ χ ∈ (Finset.univ : Finset (G →* ℂ)).erase 1, ‖E χ‖ ≤
        ∑ χ ∈ (Finset.univ : Finset (G →* ℂ)).erase 1, (E χ).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun χ _ => neg_le_of_abs_le (Complex.abs_re_le_norm _)
    simp only [Complex.one_re]
    linarith
  have : 3 / (4 * (Fintype.card G : ℝ)) = 1 / (Fintype.card G : ℝ) * (3 / 4) := by
    field_simp
  rw [this, hRe]
  exact mul_le_mul_of_nonneg_left hsumre (by positivity)
