import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_5_2_bad_primes
import Theorems.Thm_L2MinusVanishing_p245j_mertens_p
import Theorems.Thm_L2MinusVanishing_p245j_s1_lower
import Theorems.Thm_L2MinusVanishing_p245j_v1_lower
import Theorems.Thm_L2MinusVanishing_p245j_qw_bounds
import Theorems.Thm_L2MinusVanishing_p245j_ap_window

open L2MinusVanishing Filter Topology

namespace P245J53

lemma mem_Qw_iff {w : ℝ} {ℓ : ℕ} : ℓ ∈ Qw w ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) ≤ w := by
  constructor
  · intro h
    unfold Qw primesIcc5 at h
    simp only [Finset.mem_filter, Finset.mem_Icc] at h
    exact ⟨h.2, h.1.1, (Nat.le_floor_iff' (by have := h.1.1; omega)).1 h.1.2⟩
  · rintro ⟨hp, h5, hw⟩
    unfold Qw primesIcc5
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h5, Nat.le_floor hw⟩, hp⟩

lemma dvd_M_le {w : ℝ} (hw : 5 ≤ w) {p : ℕ} (hp : p.Prime) (h : p ∣ Mw w) : (p : ℝ) ≤ w := by
  unfold Mw at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h24 | hP
  · have : p ≤ 24 := Nat.le_of_dvd (by norm_num) h24
    have hp3 : p = 2 ∨ p = 3 := by
      interval_cases p <;> first | omega | (exfalso; revert h24 hp; decide)
    rcases hp3 with rfl | rfl <;> push_cast <;> linarith
  · unfold Pw at hP
    obtain ⟨ℓ, hℓ, hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hP
    have hℓp := (mem_Qw_iff.1 hℓ)
    have : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓp.1).1 hdvd
    subst this
    exact hℓp.2.2

/-- `p₁ ∈ 𝒫_w`. -/
lemma p1_mem {w : ℝ} (hw : 5 ≤ w) {p : ℕ} (hp : p.Prime) (hpw : w < p) (hp20 : p % 20 = 19)
    (hq20 : qw w % 20 = 1) : p ∈ PwSet w := by
  refine ⟨hp, fun h => ?_, ?_, Or.inr ⟨5, ?_, Or.inr (by omega)⟩⟩
  · have := dvd_M_le hw hp h; linarith
  · intro h; rw [← h] at hq20; omega
  · exact mem_Qw_iff.2 ⟨by norm_num, le_rfl, hw⟩

lemma Pw_pos' (w : ℝ) : 0 < Pw w := by
  unfold Pw; apply Finset.prod_pos; intro ℓ hℓ; exact (mem_Qw_iff.1 hℓ).1.pos

lemma big_t {t : ℝ} (ht : 1000000000 ≤ t) : 114 * Real.log t ^ 3 ≤ t := by
  have ht0 : 0 < t := by linarith
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 6 by norm_num)
  have h2 : t ^ (1 / 6 : ℝ) / (1 / 6) = 6 * t ^ (1 / 6 : ℝ) := by ring
  rw [h2] at h1
  have h3 : Real.log t ^ 3 ≤ (6 * t ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hlog0 h1 3
  have h4 : (t ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]; norm_num
  have h5 : (6 * t ^ (1 / 6 : ℝ)) ^ 3 = 216 * Real.sqrt t := by rw [mul_pow, h4]; norm_num
  have h6 : (24624 : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by nlinarith)
  have h7 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  nlinarith [Real.sqrt_nonneg t]

lemma prod_ge (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Real.exp (∑ p ∈ s, 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le)
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h := Real.add_one_le_exp (-(1 / (p : ℝ)))
  rw [Real.exp_neg] at h
  rw [le_inv_comm₀ (Real.exp_pos _) hpos]
  linarith

lemma VR_nonneg_le (R : Finset ℕ) (hR : ∀ ℓ ∈ R, 5 ≤ ℓ) : 0 ≤ VR R ∧ VR R ≤ 1 := by
  unfold VR
  have key : ∀ ℓ ∈ R, 0 ≤ 1 - 2 / ((ℓ : ℝ) - 1) ∧ 1 - 2 / ((ℓ : ℝ) - 1) ≤ 1 := by
    intro ℓ hℓ
    have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hR ℓ hℓ
    have h1 : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : 0 ≤ 2 / ((ℓ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    constructor <;> linarith
  exact ⟨Finset.prod_nonneg (fun ℓ hℓ => (key ℓ hℓ).1), Finset.prod_le_one (fun ℓ hℓ => (key ℓ hℓ).1) (fun ℓ hℓ => (key ℓ hℓ).2)⟩

end P245J53

namespace P245J53

/-- `2 log log x ≤ x ^ (1/15)` for `log x ≥ 300`. -/
lemma loglog_small {x : ℝ} (hx0 : 0 < x) (hx : 300 ≤ Real.log x) :
    2 * Real.log (Real.log x) ≤ x ^ (1 / 15 : ℝ) := by
  set t := Real.log x with ht
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ≤ t := by have := Real.log_le_sub_one_of_pos ht0; linarith
  have h2 : x ^ (1 / 15 : ℝ) = Real.exp (t / 15) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; rw [← ht]; ring
  have h3 : (t / 15) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (t / 15) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 3
  have h4 : 2 * t ≤ (t / 15) ^ 3 / (Nat.factorial 3 : ℝ) := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]
    norm_num
    nlinarith [mul_pos ht0 ht0, sq_nonneg (t - 300)]
  rw [h2]; linarith


lemma final_chain (x t w Q Φ P p₁ Sig S1 Vc c prodv K C₁ : ℝ) (hx0 : 0 < x) (ht0 : 0 < t)
    (hQ : 0 < Q) (hQ2w : Q ≤ 2 * w) (hΦ : 0 < Φ) (hΦle : Φ ≤ 24 * P) (hP : 0 < P)
    (hp₁ : 2 ≤ p₁) (hp₁w : p₁ ≤ 2 * w) (hw5 : 5 ≤ w)
    (hVv : x / (4 * Q * Φ * t) * S1 ≤ Vc) (hSv : 1 / 2 * prodv ≤ (1 + p₁) * S1)
    (hprod : Real.exp Sig ≤ prodv)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hK : K = Real.log 1152 + Real.log 19 + max C₁ 0)
    (hSig : (1 - c) * (Real.log t - Real.log 19) - 4 * Real.log w - max C₁ 0 ≤ Sig) :
    0 < Vc ∧ Real.log (x / Vc) ≤ c * Real.log t + Real.log P + (K + 6) * Real.log w := by
  have hlog1152 : 0 ≤ Real.log 1152 := Real.log_nonneg (by norm_num)
  have hlog19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  have hC1 := le_max_right C₁ 0
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hE0 : 0 < Real.exp Sig := Real.exp_pos _
  have h1p : (0 : ℝ) < 1 + p₁ := by linarith
  have h2p : (0 : ℝ) < 2 * (1 + p₁) := by linarith
  have hS1lo : Real.exp Sig / (2 * (1 + p₁)) ≤ S1 := by
    rw [div_le_iff₀ h2p]
    linarith
  have h4qφt : 0 < 4 * Q * Φ * t := mul_pos (mul_pos (mul_pos (by norm_num) hQ) hΦ) ht0
  have hcoef : 0 < x / (4 * Q * Φ * t) := div_pos hx0 h4qφt
  have hB : x / (4 * Q * Φ * t) * (Real.exp Sig / (2 * (1 + p₁))) ≤ Vc :=
    le_trans (mul_le_mul_of_nonneg_left hS1lo hcoef.le) hVv
  have hBpos : 0 < x / (4 * Q * Φ * t) * (Real.exp Sig / (2 * (1 + p₁))) :=
    mul_pos hcoef (div_pos hE0 h2p)
  have hVpos : 0 < Vc := lt_of_lt_of_le hBpos hB
  refine ⟨hVpos, ?_⟩
  have hxV : x / Vc ≤ (4 * Q * Φ * t * (2 * (1 + p₁))) / Real.exp Sig := by
    calc x / Vc ≤ x / (x / (4 * Q * Φ * t) * (Real.exp Sig / (2 * (1 + p₁)))) :=
          div_le_div_of_nonneg_left hx0.le hBpos hB
      _ = _ := by field_simp
  have hxVpos : 0 < x / Vc := div_pos hx0 hVpos
  have hApos : 0 < 4 * Q * Φ * t * (2 * (1 + p₁)) := mul_pos h4qφt h2p
  have hlog1 : Real.log (x / Vc) ≤ Real.log (4 * Q * Φ * t * (2 * (1 + p₁))) - Sig := by
    have := Real.log_le_log hxVpos hxV
    rw [Real.log_div hApos.ne' hE0.ne', Real.log_exp] at this
    exact this
  have hw0 : 0 < w := by linarith
  have hA : 4 * Q * Φ * t * (2 * (1 + p₁)) ≤ 1152 * w ^ 2 * P * t := by
    have a1 : 4 * Q ≤ 4 * (2 * w) := by linarith
    have a2 : 4 * Q * Φ ≤ 4 * (2 * w) * (24 * P) := mul_le_mul a1 hΦle hΦ.le (by linarith)
    have a3 : 4 * Q * Φ * t ≤ 4 * (2 * w) * (24 * P) * t := mul_le_mul_of_nonneg_right a2 ht0.le
    have a4 : 2 * (1 + p₁) ≤ 2 * (3 * w) := by linarith
    have b1 : (0 : ℝ) ≤ 4 * (2 * w) := by linarith
    have b2 : (0 : ℝ) ≤ 24 * P := by linarith
    have a5 : 0 ≤ 4 * (2 * w) * (24 * P) * t := mul_nonneg (mul_nonneg b1 b2) ht0.le
    have := mul_le_mul a3 a4 h2p.le a5
    calc _ ≤ _ := this
      _ = _ := by ring
  have hlogA : Real.log (4 * Q * Φ * t * (2 * (1 + p₁))) ≤
      Real.log 1152 + 2 * Real.log w + Real.log P + Real.log t := by
    refine (Real.log_le_log hApos hA).trans ?_
    have hw2 : (0 : ℝ) < w ^ 2 := pow_pos hw0 2
    have e1 : (0 : ℝ) < 1152 * w ^ 2 := mul_pos (by norm_num) hw2
    have e2 : (0 : ℝ) < 1152 * w ^ 2 * P := mul_pos e1 hP
    rw [Real.log_mul e2.ne' ht0.ne', Real.log_mul e1.ne' hP.ne',
      Real.log_mul (by norm_num) hw2.ne', Real.log_pow]
    push_cast; linarith
  have hlogw1 : 1 ≤ Real.log w := by
    have : Real.log 5 ≤ Real.log w := Real.log_le_log (by norm_num) hw5
    have h5 : (1:ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hlog19c : (1 - c) * Real.log 19 ≤ Real.log 19 := by nlinarith
  have hK' : K ≤ K * Real.log w := by nlinarith
  have hexp : (1 - c) * (Real.log t - Real.log 19) = (1 - c) * Real.log t - (1 - c) * Real.log 19 := by ring
  rw [hK] at hK' ⊢
  nlinarith


lemma v_facts (x w p₁ y₀ : ℝ) (hxe : Real.exp (1000000000 + 15 * |y₀|) ≤ x) (hw5 : 5 ≤ w)
    (hwL : w ≤ Real.log (Real.log x)) (hp₁2 : 2 ≤ p₁) (hp₁2w : p₁ ≤ 2 * w) :
    y₀ ≤ x ^ (1 / 3 : ℝ) / p₁ ∧
      Real.log (Real.log x) - Real.log 19 ≤ Real.log (Real.log ((x ^ (1 / 3 : ℝ) / p₁) ^ (1 / 6 : ℝ))) ∧
      Real.exp (Real.log w ^ 3) ≤ (x ^ (1 / 3 : ℝ) / p₁) ^ (1 / 6 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  set t := Real.log x with ht
  have ht9 : 1000000000 + 15 * |y₀| ≤ t := by
    have := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at this
  have hy0abs := abs_nonneg y₀
  have ht0 : 0 < t := by linarith
  have ht1 : 1000000000 ≤ t := by linarith
  set L := Real.log t with hL
  have hL1 : 1 ≤ L := by
    have : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hp₁pos : (0 : ℝ) < p₁ := by linarith
  have hp₁L : p₁ ≤ 2 * L := by linarith
  have hbig := big_t ht1
  have hL3 : L ≤ L ^ 3 := by nlinarith [one_le_pow₀ (n := 2) hL1]
  have hp₁t : 57 * p₁ ≤ t := by nlinarith
  have hlogp₁ : Real.log p₁ ≤ t / 57 := by
    have := Real.log_le_sub_one_of_pos hp₁pos; linarith
  have hlogp₁0 : 0 ≤ Real.log p₁ := Real.log_nonneg (by linarith)
  set X := x ^ (1 / 3 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hx0 _
  have hLsmall := loglog_small hx0 (by linarith : 300 ≤ Real.log x)
  have hy : y₀ ≤ X / p₁ := by
    have h1 : p₁ ≤ x ^ (1 / 15 : ℝ) := by linarith
    have h2 : x ^ (4 / 15 : ℝ) ≤ X / p₁ := by
      rw [le_div_iff₀ hp₁pos]
      calc x ^ (4 / 15 : ℝ) * p₁ ≤ x ^ (4 / 15 : ℝ) * x ^ (1 / 15 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le _)
        _ = X := by rw [← Real.rpow_add hx0, hX]; norm_num
    have h3 : x ^ (4 / 15 : ℝ) = Real.exp (t * (4 / 15)) := by
      rw [Real.rpow_def_of_pos hx0]
    have h4 := Real.add_one_le_exp (t * (4 / 15))
    have h5 : y₀ ≤ |y₀| := le_abs_self _
    rw [h3] at h2
    nlinarith
  set v := (X / p₁) ^ (1 / 6 : ℝ) with hv
  have hy0 : 0 < X / p₁ := by positivity
  have hv0 : 0 < v := Real.rpow_pos_of_pos hy0 _
  have hlogv : Real.log v = (t / 3 - Real.log p₁) / 6 := by
    rw [hv, Real.log_rpow hy0, Real.log_div hX0.ne' hp₁pos.ne', hX, Real.log_rpow hx0]; rw [← ht]; ring
  have hlogv_lo : t / 19 ≤ Real.log v := by rw [hlogv]; linarith
  have hllv_lo : L - Real.log 19 ≤ Real.log (Real.log v) := by
    have := Real.log_le_log (by positivity) hlogv_lo
    rw [Real.log_div ht0.ne' (by norm_num)] at this
    linarith
  have hlogw : Real.log w ≤ L := by
    have := Real.log_le_sub_one_of_pos (show 0 < w by linarith); linarith
  have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hv_ge : Real.exp (Real.log w ^ 3) ≤ v := by
    have h1 : Real.log w ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hlogw0 hlogw 3
    have h2 : Real.log w ^ 3 ≤ Real.log v := by linarith
    calc Real.exp (Real.log w ^ 3) ≤ Real.exp (Real.log v) := Real.exp_le_exp.2 h2
      _ = v := Real.exp_log hv0
  exact ⟨hy, hllv_lo, hv_ge⟩

lemma coef_facts (w : ℝ) (η : ℝ → ℝ) (hw5 : 5 ≤ w) (hηw : |η w| < 1) :
    0 ≤ (1 / 2) * VR (Qw w) * (1 + η w) ∧ (1 / 2) * VR (Qw w) * (1 + η w) ≤ 1 := by
  have hVR := VR_nonneg_le (Qw w) (fun ℓ hℓ => (mem_Qw_iff.1 hℓ).2.1)
  have hηw' := abs_lt.1 hηw
  constructor
  · have : 0 ≤ 1 + η w := by linarith
    have := hVR.1; positivity
  · have h1 : 1 + η w ≤ 2 := by linarith
    have h2 : 0 ≤ 1 + η w := by linarith
    calc 1 / 2 * VR (Qw w) * (1 + η w) ≤ 1 / 2 * 1 * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hVR.2 (by norm_num)) h1 h2 (by norm_num)
      _ = 1 := by norm_num

end P245J53

open P245J53 in
theorem solution :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∃ w₂ x₀ C'' : ℝ, ∀ x w : ℝ, x₀ ≤ x → w₂ ≤ w →
      w ≤ Real.log (Real.log x) → Real.log (Pw w) ≤ Real.log (Real.log x) / 2 →
        0 < (V1count x : ℝ) ∧
          Real.log (x / (V1count x : ℝ)) ≤
            (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log x) + Real.log (Pw w) +
              C'' * Real.log w := by
  classical
  obtain ⟨C', w₀', η, hη, h52⟩ := lemma_5_2_bad_primes
  obtain ⟨C₁, w₁', hMP⟩ := p245j_mertens_p η C' w₀' h52
  obtain ⟨y₀, hS⟩ := p245j_s1_lower
  obtain ⟨w₁, x₁, hV⟩ := p245j_v1_lower
  obtain ⟨wq, hwq⟩ := p245j_qw_bounds
  obtain ⟨w₂₀, hw₂₀⟩ := p245j_ap_window 20 19 (by norm_num) (by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num)
  obtain ⟨wη, hwη⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hη) 1 one_pos)
  set K : ℝ := Real.log 1152 + Real.log 19 + max C₁ 0 with hK
  have hlog1152 : 0 ≤ Real.log 1152 := Real.log_nonneg (by norm_num)
  have hlog19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K := by
    have := le_max_right C₁ 0
    rw [hK]; linarith
  refine ⟨η, hη, max (max (max w₀' w₁') (max w₁ wq)) (max (max w₂₀ wη) 5),
    max x₁ (Real.exp (1000000000 + 15 * |y₀|)), K + 6, ?_⟩
  intro x w hx hw hwL hPw
  simp only [max_le_iff] at hw
  obtain ⟨⟨⟨hw0', hw1'⟩, hw1, hwq'⟩, ⟨hw20, hwη'⟩, hw5⟩ := hw
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp (1000000000 + 15 * |y₀|) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have ht0 : 0 < Real.log x := by
    have : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hxe
      rw [Real.log_exp] at this
      have := abs_nonneg y₀
      linarith
    linarith
  obtain ⟨hqp, hq40, hqw, hq2w⟩ := hwq w hwq'
  obtain ⟨p₁, hp₁, hp₁m, hp₁w, hp₁2w⟩ := hw₂₀ w hw20
  have hp₁20 : p₁ % 20 = 19 := by
    have := Int.natCast_modEq_iff.1 (show ((p₁ : ℕ) : ℤ) ≡ ((19 : ℕ) : ℤ) [ZMOD ((20 : ℕ) : ℤ)] by exact_mod_cast hp₁m)
    simpa [Nat.ModEq] using this
  have hp₁4 : p₁ % 4 = 3 := by omega
  have hp₁mem : p₁ ∈ PwSet w := p1_mem hw5 hp₁ hp₁w hp₁20 (by omega)
  have hqpos : (0 : ℝ) < qw w := by exact_mod_cast hqp.pos
  have hp₁2 : (2 : ℝ) ≤ p₁ := by exact_mod_cast hp₁.two_le
  have hηw : |η w| < 1 := by have := hwη w hwη'; simpa [Real.dist_eq] using this
  obtain ⟨hy, hllv_lo, hv_ge⟩ := v_facts x w p₁ y₀ hxe hw5 hwL hp₁2 hp₁2w
  have hMPv := hMP w _ hw1' hv_ge
  have hSv := hS w (x ^ (1 / 3 : ℝ)) p₁ hw5 hp₁mem hp₁4 hy
  have hVv := hV x w hx1 hw1 hwL hPw
  have hprod := prod_ge ((Finset.Icc 1 ⌊(x ^ (1 / 3 : ℝ) / p₁) ^ (1 / 6 : ℝ)⌋₊).filter
      (fun p : ℕ => p ∈ PwSet w)) (fun p hp => (Finset.mem_filter.1 hp).2.1)
  have hMq : (Mw w : ℝ) = 24 * (Pw w : ℝ) := by unfold Mw; push_cast; ring
  have hPwpos : (0 : ℝ) < Pw w := by exact_mod_cast Pw_pos' w
  have hφpos : (0 : ℝ) < (Nat.totient (Mw w) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by unfold Mw; have := Pw_pos' w; omega)
  have hφle : (Nat.totient (Mw w) : ℝ) ≤ 24 * (Pw w : ℝ) := by
    rw [← hMq]; exact_mod_cast Nat.totient_le _
  obtain ⟨hc0, hc1⟩ := coef_facts w η hw5 hηw
  have hlogw0' : 0 < Real.log w := by
    have : Real.log 5 ≤ Real.log w := Real.log_le_log (by norm_num) hw5
    have h5 : (1:ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hSig_lo : (1 - (1 / 2) * VR (Qw w) * (1 + η w)) * (Real.log (Real.log x) - Real.log 19) -
      4 * Real.log w - max C₁ 0 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊(x ^ (1 / 3 : ℝ) / p₁) ^ (1 / 6 : ℝ)⌋₊).filter (fun p : ℕ => p ∈ PwSet w),
        (1 : ℝ) / p := by
    have hcc : 0 ≤ 1 - (1 / 2) * VR (Qw w) * (1 + η w) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hllv_lo hcc
    have h2 : Real.log (Real.log w) ≤ Real.log w := by
      have := Real.log_le_sub_one_of_pos hlogw0'; linarith
    have h3 := le_max_left C₁ 0
    linarith
  exact final_chain x (Real.log x) w (qw w : ℝ) (Nat.totient (Mw w) : ℝ) (Pw w : ℝ) (p₁ : ℝ) _ _
    (V1count x : ℝ) ((1 / 2) * VR (Qw w) * (1 + η w)) _ K C₁
    hx0 ht0 hqpos hq2w hφpos hφle hPwpos hp₁2 hp₁2w hw5 hVv hSv hprod hc0 hc1 hK hSig_lo
