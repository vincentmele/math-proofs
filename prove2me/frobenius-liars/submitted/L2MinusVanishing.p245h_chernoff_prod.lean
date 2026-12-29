import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245h_prime_sq_tail

namespace L2MinusVanishing

lemma chp_mem {Y : ℝ} {ℓ : ℕ} (h : ℓ ∈ primesIcc5 Y) : ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≤ ⌊Y⌋₊ := by
  unfold primesIcc5 at h
  rw [Finset.mem_filter, Finset.mem_Icc] at h
  exact ⟨h.2, h.1.1, h.1.2⟩

lemma chp_factor_pos {ℓ : ℕ} (h : 5 ≤ ℓ) : 0 < 1 - 2 / ((ℓ : ℝ) - 1) := by
  have : (5 : ℝ) ≤ ℓ := by exact_mod_cast h
  rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma chp_factor_le_one {ℓ : ℕ} (h : 5 ≤ ℓ) : 1 - 2 / ((ℓ : ℝ) - 1) ≤ 1 := by
  have : (5 : ℝ) ≤ ℓ := by exact_mod_cast h
  have : 0 ≤ 2 / ((ℓ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  linarith

/-- `x_ℓ ≥ 1`. -/
lemma chp_x_ge_one {ℓ : ℕ} (h : 5 ≤ ℓ) {w : ℝ} (hw : 0 ≤ w) :
    1 ≤ (1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (chp_factor_pos h) (chp_factor_le_one h) (by linarith)

lemma chp_exp_sub_one {t : ℝ} : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos t
  nlinarith

/-- For `ℓ ≥ 9` and `ℓ ≥ w ≥ 0`: `x_ℓ - 1 ≤ 64 w / ℓ`. -/
lemma chp_big {ℓ : ℕ} (hℓ : 9 ≤ ℓ) {w : ℝ} (hw : 0 ≤ w) (hwℓ : w ≤ ℓ) :
    (1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1 ≤ 64 * w / ℓ := by
  have hl9 : (9 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hl0 : (0 : ℝ) < ℓ := by linarith
  set u := 1 - 2 / ((ℓ : ℝ) - 1) with hu
  have hu0 : 0 < u := chp_factor_pos (by omega)
  have hu1 : u ≤ 1 := chp_factor_le_one (by omega)
  have hL : -Real.log u ≤ 3 / ℓ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hu0)
    rw [Real.log_inv] at h1
    have h2 : u⁻¹ - 1 = 2 / ((ℓ : ℝ) - 3) := by
      have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
      have h3 : (ℓ : ℝ) - 3 ≠ 0 := by linarith
      rw [hu, show 1 - 2 / ((ℓ : ℝ) - 1) = ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) by field_simp; ring,
        inv_div]
      field_simp
      ring
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith) hl0]; linarith
  have hL0 : 0 ≤ -Real.log u := by
    have := Real.log_nonpos hu0.le hu1; linarith
  set t := w * (-Real.log u) with ht
  have ht0 : 0 ≤ t := mul_nonneg hw hL0
  have ht3 : t ≤ 3 * w / ℓ := by
    calc t ≤ w * (3 / ℓ) := mul_le_mul_of_nonneg_left hL hw
      _ = 3 * w / ℓ := by ring
  have ht3' : t ≤ 3 := by
    refine ht3.trans ?_
    rw [div_le_iff₀ hl0]; linarith
  have hx : u ^ (-w) = Real.exp t := by
    rw [Real.rpow_def_of_pos hu0, ht]; ring_nf
  rw [hx]
  have he3 : Real.exp t ≤ 21 := by
    refine (Real.exp_le_exp.2 ht3').trans ?_
    have h := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 3
    linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 21 by norm_num]
  calc Real.exp t - 1 ≤ t * Real.exp t := chp_exp_sub_one
    _ ≤ (3 * w / ℓ) * 21 := mul_le_mul ht3 he3 (Real.exp_pos _).le (by positivity)
    _ ≤ 64 * w / ℓ := by
      rw [show (3 * w / ℓ) * 21 = 63 * w / ℓ by ring]
      exact div_le_div_of_nonneg_right (by linarith) hl0.le

end L2MinusVanishing

open L2MinusVanishing

theorem solution :
    ∃ w₁ : ℝ, ∀ (Y w : ℝ), w₁ ≤ w → w ≤ Y →
      ∏ ℓ ∈ primesIcc5 Y, (1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ)) ≤
        Real.exp 1 * VR (primesIcc5 w) ^ (-w) := by
  refine ⟨Real.exp 300, fun Y w hw hwY => ?_⟩
  have hw0 : 0 < w := lt_of_lt_of_le (Real.exp_pos _) hw
  have hlogw : 300 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos _) hw
    rwa [Real.log_exp] at this
  have hw300 : (301 : ℝ) ≤ w := by
    have := Real.add_one_le_exp (300 : ℝ); linarith
  set T := primesIcc5 Y with hT
  set φ : ℕ → ℝ := fun ℓ => 1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ) with hφ
  set x : ℕ → ℝ := fun ℓ => (1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) with hx
  have hxge : ∀ ℓ ∈ T, 1 ≤ x ℓ := fun ℓ h => chp_x_ge_one (chp_mem h).2.1 hw0.le
  have hφ_nonneg : ∀ ℓ ∈ T, 0 ≤ φ ℓ := by
    intro ℓ h
    have h1 := hxge ℓ h
    have hl : (0 : ℝ) < ℓ := by
      have : (5 : ℝ) ≤ ℓ := by exact_mod_cast (chp_mem h).2.1
      linarith
    have : 0 ≤ (x ℓ - 1) / ℓ := div_nonneg (by linarith) hl.le
    simp only [hφ]
    simp only [hx] at this
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun ℓ : ℕ => (ℓ : ℝ) ≤ w)]
  -- small primes
  have hA : ∏ ℓ ∈ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w), φ ℓ ≤ VR (primesIcc5 w) ^ (-w) := by
    have h1 : ∏ ℓ ∈ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w), φ ℓ ≤
        ∏ ℓ ∈ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w), x ℓ := by
      refine Finset.prod_le_prod (fun ℓ h => hφ_nonneg ℓ (Finset.mem_filter.1 h).1) (fun ℓ h => ?_)
      have h' := Finset.mem_filter.1 h
      have hℓ0 : (1 : ℝ) ≤ ℓ := by
        have : (5 : ℝ) ≤ ℓ := by exact_mod_cast (chp_mem h'.1).2.1
        linarith
      have hge := hxge ℓ h'.1
      have : (x ℓ - 1) / ℓ ≤ x ℓ - 1 := div_le_self (by linarith) hℓ0
      simp only [hφ]
      simp only [hx] at this hge ⊢
      linarith
    have hsub : T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w) ⊆ primesIcc5 w := by
      intro ℓ h
      have h' := Finset.mem_filter.1 h
      have hm := chp_mem h'.1
      unfold primesIcc5
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm.2.1, (Nat.le_floor_iff hw0.le).2 h'.2⟩, hm.1⟩
    have h2 : ∏ ℓ ∈ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w), x ℓ ≤ ∏ ℓ ∈ primesIcc5 w, x ℓ := by
      rw [← Finset.prod_sdiff hsub]
      have hone : 1 ≤ ∏ ℓ ∈ primesIcc5 w \ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w), x ℓ := by
        have := Finset.prod_le_prod (s := primesIcc5 w \ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w))
          (f := fun _ => (1 : ℝ)) (g := x) (fun _ _ => zero_le_one) (fun ℓ h => by
            have hm := chp_mem (Finset.mem_sdiff.1 h).1
            exact chp_x_ge_one hm.2.1 hw0.le)
        simpa using this
      have hpos : 0 ≤ ∏ ℓ ∈ T.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ w), x ℓ :=
        Finset.prod_nonneg (fun ℓ h => by linarith [hxge ℓ (Finset.mem_filter.1 h).1])
      nlinarith
    have h3 : VR (primesIcc5 w) ^ (-w) = ∏ ℓ ∈ primesIcc5 w, x ℓ := by
      unfold VR
      rw [Real.finsetProd_rpow]
      intro ℓ hℓ
      exact (chp_factor_pos (chp_mem hℓ).2.1).le
    rw [h3]; exact h1.trans h2
  -- large primes
  have hB : ∏ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), φ ℓ ≤ Real.exp 1 := by
    have hterm : ∀ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w),
        φ ℓ ≤ Real.exp (64 * w / (ℓ : ℝ) ^ 2) := by
      intro ℓ h
      have h' := Finset.mem_filter.1 h
      have hwℓ : w < ℓ := not_le.1 h'.2
      have hl9 : 9 ≤ ℓ := by
        have : (9 : ℝ) < ℓ := by linarith
        exact_mod_cast this.le
      have hl0 : (0 : ℝ) < ℓ := by linarith
      have hb := chp_big hl9 hw0.le hwℓ.le
      have h1 : φ ℓ ≤ 1 + 64 * w / (ℓ : ℝ) ^ 2 := by
        simp only [hφ]
        have : ((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ ≤ (64 * w / ℓ) / ℓ :=
          div_le_div_of_nonneg_right hb hl0.le
        rw [div_div, ← sq] at this
        linarith
      have h2 := Real.add_one_le_exp (64 * w / (ℓ : ℝ) ^ 2)
      linarith
    calc ∏ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), φ ℓ
        ≤ ∏ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), Real.exp (64 * w / (ℓ : ℝ) ^ 2) :=
          Finset.prod_le_prod (fun ℓ h => hφ_nonneg ℓ (Finset.mem_filter.1 h).1) hterm
      _ = Real.exp (∑ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), 64 * w / (ℓ : ℝ) ^ 2) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          have hsq := p245h_prime_sq_tail w (by linarith) ⌊Y⌋₊
          have hsub : T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w) ⊆
              (Finset.Icc 1 ⌊Y⌋₊).filter (fun p : ℕ => p.Prime ∧ w < (p : ℝ)) := by
            intro ℓ h
            have h' := Finset.mem_filter.1 h
            have hm := chp_mem h'.1
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, hm.2.2⟩, hm.1, not_le.1 h'.2⟩
          have h1 : ∑ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤
              4 / (w * Real.log w) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans hsq
          have h2 : ∑ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), 64 * w / (ℓ : ℝ) ^ 2 =
              64 * w * ∑ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), (1 : ℝ) / (ℓ : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun ℓ _ => by ring)
          rw [h2]
          calc 64 * w * ∑ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), (1 : ℝ) / (ℓ : ℝ) ^ 2
              ≤ 64 * w * (4 / (w * Real.log w)) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 256 / Real.log w := by field_simp; ring
            _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hBnn : 0 ≤ ∏ ℓ ∈ T.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ w), φ ℓ :=
    Finset.prod_nonneg (fun ℓ h => hφ_nonneg ℓ (Finset.mem_filter.1 h).1)
  have hVnn : 0 ≤ VR (primesIcc5 w) ^ (-w) :=
    Real.rpow_nonneg (Finset.prod_nonneg (fun ℓ hℓ => (chp_factor_pos (chp_mem hℓ).2.1).le)) _
  calc _ ≤ VR (primesIcc5 w) ^ (-w) * Real.exp 1 := mul_le_mul hA hB hBnn hVnn
    _ = _ := by ring
