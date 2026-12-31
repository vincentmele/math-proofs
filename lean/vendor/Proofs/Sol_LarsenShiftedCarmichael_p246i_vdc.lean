/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_vdc`, Prove2Me theorem 0cafc22d-ada3-5725-9baf-069a57ec5059
  https://prove2.me/theorems/0cafc22d-ada3-5725-9baf-069a57ec5059
Submission a2645445-f51b-495e-9dab-ed4f9c1eeba7 by vincentmele,
  submitted 2026-12-30 09:40 UTC, accepted 2026-12-30 09:42 UTC.
Statement by vincentmele, published 2026-12-30 09:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 09:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_vdc`;
  24 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# A uniform bound for `∫ e^{iΦ} h` with `Φ(t) = λt - n(t log t - t)`

`Φ'(t) = λ - n log t`, `Φ''(t) = -n/t`, stationary point `t₀ = e^{λ/n}`. One integration by parts
`∫_α^β e^{iΦ} h = [e^{iΦ} h/(iΦ')]_α^β - ∫_α^β e^{iΦ} (h'/(iΦ') - h Φ''/(iΦ'^2))` on each interval where `Φ' ≠ 0`
gives `|∫_α^β e^{iΦ} h| ≤ |h(α)|/|Φ'(α)| + |h(β)|/|Φ'(β)| + ∫_α^β (|h'|/|Φ'| + |h| |Φ''|/Φ'^2)`.
Applied on `[t₁, t₀/2]` and `[2t₀, T]` (`|Φ'| ≥ n log 2`), on `[t₀/2, t₀-δ]` and `[t₀+δ, 2t₀]`
(`|Φ'| ≥ n|t-t₀|/(2t₀)`, `δ = √(t₀/n)`), with the trivial bound on `|t - t₀| ≤ δ`, this gives `O(a + b)`.
-/

open Complex MeasureTheory Set Filter Topology intervalIntegral

namespace P246iVdc

/-- Integration by parts bound for `∫ e^{iΦ} h` where `Φ' ≠ 0`. -/
private lemma ibp_bound {α β : ℝ} (hαβ : α ≤ β) {Φ Φ' Φ'' : ℝ → ℝ} {h h' : ℝ → ℂ}
    (hΦ : ∀ t ∈ Icc α β, HasDerivAt Φ (Φ' t) t) (hΦ' : ∀ t ∈ Icc α β, HasDerivAt Φ' (Φ'' t) t)
    (hΦ''c : ContinuousOn Φ'' (Icc α β)) (hne : ∀ t ∈ Icc α β, Φ' t ≠ 0)
    (hh : ∀ t ∈ Icc α β, HasDerivAt h (h' t) t) (hh'c : ContinuousOn h' (Icc α β)) :
    ‖∫ t in α..β, Complex.exp ((Φ t : ℂ) * I) * h t‖ ≤
      ‖h α‖ / |Φ' α| + ‖h β‖ / |Φ' β| +
        ∫ t in α..β, (‖h' t‖ / |Φ' t| + ‖h t‖ * |Φ'' t| / (Φ' t) ^ 2) := by
  have hIcc : uIcc α β = Icc α β := uIcc_of_le hαβ
  -- continuity facts
  have hΦc : ContinuousOn Φ (Icc α β) := fun t ht => (hΦ t ht).continuousAt.continuousWithinAt
  have hΦ'c : ContinuousOn Φ' (Icc α β) := fun t ht => (hΦ' t ht).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (Icc α β) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  -- the primitive
  set F : ℝ → ℂ := fun t => -I * Complex.exp ((Φ t : ℂ) * I) * h t / (Φ' t : ℂ) with hF
  set g : ℝ → ℂ := fun t => Complex.exp ((Φ t : ℂ) * I) *
    (-I * h' t / (Φ' t : ℂ) + I * h t * (Φ'' t : ℂ) / (Φ' t : ℂ) ^ 2) with hg
  have hFd : ∀ t ∈ Icc α β, HasDerivAt F (Complex.exp ((Φ t : ℂ) * I) * h t + g t) t := by
    intro t ht
    have hΦ0 : (Φ' t : ℂ) ≠ 0 := by exact_mod_cast hne t ht
    have h1 : HasDerivAt (fun t => Complex.exp ((Φ t : ℂ) * I)) (Complex.exp ((Φ t : ℂ) * I) * ((Φ' t : ℂ) * I)) t :=
      (((hΦ t ht).ofReal_comp).mul_const I).cexp
    have h2 : HasDerivAt (fun t => (Φ' t : ℂ)) (Φ'' t : ℂ) t := (hΦ' t ht).ofReal_comp
    have h3 := ((h1.const_mul (-I)).mul (hh t ht)).div h2 hΦ0
    refine h3.congr_deriv ?_
    simp only [hg, Pi.mul_apply]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hcg : ContinuousOn g (Icc α β) := by
    simp only [hg]
    refine ContinuousOn.mul ((continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hΦc).mul
      continuousOn_const))) ?_
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.mul hh'c).div (continuous_ofReal.comp_continuousOn hΦ'c)
        (fun t ht => by exact_mod_cast hne t ht)
    · exact ((continuousOn_const.mul hhc).mul (continuous_ofReal.comp_continuousOn hΦ''c)).div
        ((continuous_ofReal.comp_continuousOn hΦ'c).pow 2)
        (fun t ht => pow_ne_zero _ (by exact_mod_cast hne t ht))
  have hcf : ContinuousOn (fun t => Complex.exp ((Φ t : ℂ) * I) * h t) (Icc α β) :=
    (continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hΦc).mul continuousOn_const)).mul hhc
  have hint_f : IntervalIntegrable (fun t => Complex.exp ((Φ t : ℂ) * I) * h t) volume α β :=
    (hIcc ▸ hcf).intervalIntegrable
  have hint_g : IntervalIntegrable g volume α β := (hIcc ▸ hcg).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun t ht => hFd t (hIcc ▸ ht)) (hint_f.add hint_g)
  rw [intervalIntegral.integral_add hint_f hint_g] at hFTC
  have heq : ∫ t in α..β, Complex.exp ((Φ t : ℂ) * I) * h t = F β - F α - ∫ t in α..β, g t := by
    rw [← hFTC]; ring
  rw [heq]
  have hnF : ∀ t ∈ Icc α β, ‖F t‖ = ‖h t‖ / |Φ' t| := by
    intro t ht
    simp only [hF, norm_div, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs]
  have hng : ∀ t ∈ Icc α β, ‖g t‖ ≤ ‖h' t‖ / |Φ' t| + ‖h t‖ * |Φ'' t| / (Φ' t) ^ 2 := by
    intro t ht
    simp only [hg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      sq_abs]
  have hgint : ‖∫ t in α..β, g t‖ ≤ ∫ t in α..β, (‖h' t‖ / |Φ' t| + ‖h t‖ * |Φ'' t| / (Φ' t) ^ 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hαβ).trans ?_
    refine intervalIntegral.integral_mono_on hαβ (hint_g.norm) ?_ (fun t ht => hng t ht)
    refine ContinuousOn.intervalIntegrable_of_Icc hαβ ?_
    refine ContinuousOn.add ?_ ?_
    · exact (continuous_norm.comp_continuousOn hh'c).div (continuous_abs.comp_continuousOn hΦ'c)
        (fun t ht => abs_ne_zero.mpr (hne t ht))
    · exact ((continuous_norm.comp_continuousOn hhc).mul (continuous_abs.comp_continuousOn hΦ''c)).div
        (hΦ'c.pow 2) (fun t ht => pow_ne_zero _ (hne t ht))
  calc ‖F β - F α - ∫ t in α..β, g t‖ ≤ ‖F β‖ + ‖F α‖ + ‖∫ t in α..β, g t‖ := by
        refine (norm_sub_le _ _).trans ?_
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by
        rw [hnF β ⟨hαβ, le_rfl⟩, hnF α ⟨le_rfl, hαβ⟩]
        linarith [hgint]

/-- The phase `Φ(t) = λt - n(t log t - t)` and its derivatives. -/
private noncomputable def ph (lam : ℝ) (n : ℕ) (t : ℝ) : ℝ := lam * t - (n : ℝ) * (t * Real.log t - t)
private noncomputable def dph (lam : ℝ) (n : ℕ) (t : ℝ) : ℝ := lam - (n : ℝ) * Real.log t
private noncomputable def ddph (n : ℕ) (t : ℝ) : ℝ := -(n : ℝ) / t

private lemma ph_deriv (lam : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (ph lam n) (dph lam n t) t := by
  have h := ((hasDerivAt_id' t).const_mul lam).sub
    (((Real.hasDerivAt_mul_log ht.ne').sub (hasDerivAt_id' t)).const_mul (n : ℝ))
  unfold ph dph
  refine h.congr_deriv ?_
  ring

private lemma dph_deriv (lam : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (dph lam n) (ddph n t) t := by
  have h := (hasDerivAt_const t lam).sub ((Real.hasDerivAt_log ht.ne').const_mul (n : ℝ))
  unfold dph ddph
  refine h.congr_deriv ?_
  field_simp
  ring

private lemma ddph_cont (n : ℕ) {α β : ℝ} (hα : 0 < α) : ContinuousOn (ddph n) (Icc α β) := by
  unfold ddph
  exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hα ht.1))

private lemma rpow_half_le_one {t : ℝ} (ht : 1 ≤ t) : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)

private lemma rpow_half_mul (t : ℝ) (ht : 0 < t) : t ^ (-(1 / 2 : ℝ)) * (1 / t) = t ^ (-(3 / 2 : ℝ)) := by
  rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Real.rpow_add ht, Real.rpow_neg_one]; ring

/-- `∫_α^β t^{-3/2} ≤ 2` for `1 ≤ α ≤ β`. -/
private lemma int_rpow_le {α β : ℝ} (hα : 1 ≤ α) (hαβ : α ≤ β) : ∫ t in α..β, t ^ (-(3 / 2 : ℝ)) ≤ 2 := by
  have h0 : (0 : ℝ) ∉ uIcc α β := by rw [uIcc_of_le hαβ]; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have e : (-(3 / 2 : ℝ)) + 1 = -(1 / 2) := by norm_num
  rw [e]
  have h1 : β ^ (-(1 / 2 : ℝ)) ≥ 0 := Real.rpow_nonneg (by linarith) _
  have h2 : α ^ (-(1 / 2 : ℝ)) ≤ 1 := rpow_half_le_one hα
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- The far pieces: `|Φ'| ≥ n log 2`. -/
private lemma piece_far {n : ℕ} (hn : 1 ≤ n) {lam a b α β : ℝ} (hα : 1 ≤ α) (hαβ : α ≤ β) {h h' : ℝ → ℂ}
    (hd : ∀ t ∈ Icc α β, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc α β))
    (ha : ∀ t ∈ Icc α β, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)))
    (hb : ∀ t ∈ Icc α β, ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ)))
    (hlow : ∀ t ∈ Icc α β, (n : ℝ) * Real.log 2 ≤ |dph lam n t|) :
    ‖∫ t in α..β, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 12 * a + 4 * b := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : 0 < (n : ℝ) * Real.log 2 := by positivity
  have hL1 : 1 ≤ 2 * ((n : ℝ) * Real.log 2) := by nlinarith
  have hlog4 : 1 ≤ 4 * (Real.log 2) ^ 2 := by nlinarith
  have ha0 : 0 ≤ a := by
    have := (norm_nonneg _).trans (ha α ⟨le_rfl, hαβ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  have hb0 : 0 ≤ b := by
    have := (norm_nonneg _).trans (hb α ⟨le_rfl, hαβ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  have hpos : ∀ t ∈ Icc α β, 0 < t := fun t ht => by linarith [ht.1]
  have hne : ∀ t ∈ Icc α β, dph lam n t ≠ 0 := fun t ht h0 => by
    have := hlow t ht; rw [h0, abs_zero] at this; linarith
  have hibp := ibp_bound hαβ (fun t ht => ph_deriv lam n (hpos t ht)) (fun t ht => dph_deriv lam n (hpos t ht))
    (ddph_cont n (by linarith)) hne hd hc
  refine hibp.trans ?_
  have hbd : ∀ t ∈ Icc α β, ‖h t‖ / |dph lam n t| ≤ 2 * a := by
    intro t ht
    rw [div_le_iff₀ (abs_pos.mpr (hne t ht))]
    calc ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)) := ha t ht
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left (rpow_half_le_one (by linarith [ht.1])) ha0
      _ ≤ 2 * a * ((n : ℝ) * Real.log 2) := by nlinarith [mul_le_mul_of_nonneg_left hL1 ha0]
      _ ≤ 2 * a * |dph lam n t| := mul_le_mul_of_nonneg_left (hlow t ht) (by linarith)
  have hint : ∫ t in α..β, (‖h' t‖ / |dph lam n t| + ‖h t‖ * |ddph n t| / (dph lam n t) ^ 2) ≤
      ∫ t in α..β, (2 * b + 4 * a) * t ^ (-(3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hαβ ?_ ?_ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hαβ (ContinuousOn.add ?_ ?_)
      · exact (continuous_norm.comp_continuousOn hc).div (continuous_abs.comp_continuousOn
          (fun t ht => (dph_deriv lam n (hpos t ht)).continuousAt.continuousWithinAt))
          (fun t ht => abs_ne_zero.mpr (hne t ht))
      · exact ((continuous_norm.comp_continuousOn (fun t ht => (hd t ht).continuousAt.continuousWithinAt)).mul
          (continuous_abs.comp_continuousOn (ddph_cont n (by linarith)))).div
          (ContinuousOn.pow (f := dph lam n) (show ContinuousOn (dph lam n) (Icc α β) from
            fun t ht => (dph_deriv lam n (hpos t ht)).continuousAt.continuousWithinAt) 2)
          (fun t ht => pow_ne_zero _ (hne t ht))
    · exact (continuousOn_const.mul (fun t ht => (Real.continuousAt_rpow_const _ _
        (Or.inl (hpos t ht).ne')).continuousWithinAt)).intervalIntegrable_of_Icc hαβ
    · intro t ht
      have ht0 := hpos t ht
      have hL' := hlow t ht
      have habs : 0 < |dph lam n t| := abs_pos.mpr (hne t ht)
      have h1 : ‖h' t‖ / |dph lam n t| ≤ 2 * b * t ^ (-(3 / 2 : ℝ)) := by
        rw [div_le_iff₀ habs]
        have hr : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
        calc ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ)) := hb t ht
          _ ≤ 2 * b * t ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * Real.log 2) := by
              nlinarith [mul_le_mul_of_nonneg_left hL1 (mul_nonneg hb0 hr)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by positivity)
      have h2 : ‖h t‖ * |ddph n t| / (dph lam n t) ^ 2 ≤ 4 * a * t ^ (-(3 / 2 : ℝ)) := by
        have hsq : ((n : ℝ) * Real.log 2) ^ 2 ≤ (dph lam n t) ^ 2 := by
          rw [← sq_abs (dph lam n t)]; exact pow_le_pow_left₀ hL.le hL' 2
        rw [div_le_iff₀ (lt_of_lt_of_le (pow_pos hL 2) hsq)]
        have hdd : |ddph n t| = (n : ℝ) * (1 / t) := by
          unfold ddph; rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos ht0]; ring
        rw [hdd]
        have hr : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
        have e := rpow_half_mul t ht0
        calc ‖h t‖ * ((n : ℝ) * (1 / t)) ≤ a * t ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * (1 / t)) :=
              mul_le_mul_of_nonneg_right (ha t ht) (by positivity)
          _ = (n : ℝ) * a * t ^ (-(3 / 2 : ℝ)) := by rw [← e]; ring
          _ ≤ 4 * a * t ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * Real.log 2) ^ 2 := by
              have hr3 : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
              have : (n : ℝ) ≤ 4 * ((n : ℝ) * Real.log 2) ^ 2 := by
                have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
                nlinarith [mul_le_mul_of_nonneg_left hlog4 (sq_nonneg (n : ℝ))]
              nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg ha0 hr3)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
  have hfin : ∫ t in α..β, (2 * b + 4 * a) * t ^ (-(3 / 2 : ℝ)) ≤ (2 * b + 4 * a) * 2 := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int_rpow_le hα hαβ) (by linarith)
  have h1 := hbd α ⟨le_rfl, hαβ⟩
  have h2 := hbd β ⟨hαβ, le_rfl⟩
  linarith

private lemma rpow_sq_neg {u t : ℝ} (hu : 0 < u) (ht : u ^ 2 ≤ t) (r : ℝ) (hr : 0 ≤ r) :
    t ^ (-r) ≤ u ^ (-(2 * r)) := by
  have h1 : t ^ (-r) ≤ (u ^ 2) ^ (-r) := Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)
  have h2 : (u ^ 2) ^ (-r) = u ^ (-(2 * r)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; congr 1; push_cast; ring
  linarith

/-- `∫_α^β (t - c)^{-2} ≤ 1/u` on one side of `c` at distance `≥ u`. -/
private lemma int_inv_sq_le {α β c u : ℝ} (hαβ : α ≤ β) (hu : 0 < u)
    (hside : (∀ t ∈ Icc α β, c + u ≤ t) ∨ (∀ t ∈ Icc α β, t ≤ c - u)) :
    ∫ t in α..β, 1 / (t - c) ^ 2 ≤ 1 / u := by
  have hne : ∀ t ∈ Icc α β, t - c ≠ 0 := by
    intro t ht
    rcases hside with h | h
    · have := h t ht; intro h0; linarith
    · have := h t ht; intro h0; linarith
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t - c) ^ 2) (Icc α β) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) (fun t ht => pow_ne_zero _ (hne t ht))
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t - c) ^ 2) volume α β := hcont.intervalIntegrable_of_Icc hαβ
  have hder : ∀ t ∈ uIcc α β, HasDerivAt (fun t : ℝ => -(1 / (t - c))) (1 / (t - c) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hαβ] at ht
    have h0 := hne t ht
    have h1 := ((hasDerivAt_id' t).sub_const c).inv h0
    have h2 : HasDerivAt (fun x : ℝ => -(1 / (x - c))) (-(-1 / (t - c) ^ 2)) t :=
      h1.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [one_div])
    refine h2.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  rcases hside with h | h
  · have ha := h α ⟨le_rfl, hαβ⟩
    have hb := h β ⟨hαβ, le_rfl⟩
    have h1 : 0 ≤ 1 / (β - c) := by apply div_nonneg <;> linarith
    have h2 : 1 / (α - c) ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith)
    linarith
  · have ha := h α ⟨le_rfl, hαβ⟩
    have hb := h β ⟨hαβ, le_rfl⟩
    have h1 : 1 / (α - c) ≤ 0 := by apply div_nonpos_of_nonneg_of_nonpos <;> linarith
    have h2 : -(1 / (β - c)) ≤ 1 / u := by
      have : -(1 / (β - c)) = 1 / (c - β) := by rw [show c - β = -(β - c) by ring, one_div_neg_eq_neg_one_div]
      rw [this]; exact one_div_le_one_div_of_le hu (by linarith)
    linarith

/-- The near pieces: `u² ≤ t ≤ 4u²`, `|t - c| ≥ u` on one side, `c = 2u²`. -/
private lemma piece_near {n : ℕ} (hn : 1 ≤ n) {lam a b α β c u : ℝ} (hu : 1 ≤ u) (hα : 1 ≤ α) (hαβ : α ≤ β)
    {h h' : ℝ → ℂ}
    (hd : ∀ t ∈ Icc α β, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Icc α β))
    (ha : ∀ t ∈ Icc α β, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)))
    (hb : ∀ t ∈ Icc α β, ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ)))
    (hreg : ∀ t ∈ Icc α β, u ^ 2 ≤ t ∧ t ≤ 4 * u ^ 2)
    (hside : (∀ t ∈ Icc α β, c + u ≤ t) ∨ (∀ t ∈ Icc α β, t ≤ c - u))
    (hlow : ∀ t ∈ Icc α β, (n : ℝ) * |t - c| / (4 * u ^ 2) ≤ |dph lam n t|) :
    ‖∫ t in α..β, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 24 * a + 12 * b := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : 0 < u := by linarith
  have ha0 : 0 ≤ a := by
    have := (norm_nonneg _).trans (ha α ⟨le_rfl, hαβ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  have hb0 : 0 ≤ b := by
    have := (norm_nonneg _).trans (hb α ⟨le_rfl, hαβ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  have hpos : ∀ t ∈ Icc α β, 0 < t := fun t ht => by linarith [ht.1]
  have hdist : ∀ t ∈ Icc α β, u ≤ |t - c| := by
    intro t ht
    rcases hside with h | h
    · have := h t ht; rw [abs_of_nonneg (by linarith)]; linarith
    · have := h t ht; rw [abs_of_nonpos (by linarith)]; linarith
  have hlow' : ∀ t ∈ Icc α β, (n : ℝ) / (4 * u) ≤ |dph lam n t| := by
    intro t ht
    refine le_trans ?_ (hlow t ht)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hdist t ht) (by positivity : (0 : ℝ) ≤ 4 * n * u)]
  have hne : ∀ t ∈ Icc α β, dph lam n t ≠ 0 := fun t ht h0 => by
    have := hlow' t ht; rw [h0, abs_zero] at this
    have : 0 < (n : ℝ) / (4 * u) := by positivity
    linarith
  have hA : ∀ t ∈ Icc α β, ‖h t‖ ≤ a / u := by
    intro t ht
    have := rpow_sq_neg hu0 (hreg t ht).1 (1 / 2) (by norm_num)
    rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one] at this
    calc ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)) := ha t ht
      _ ≤ a * u⁻¹ := mul_le_mul_of_nonneg_left this ha0
      _ = a / u := by rw [div_eq_mul_inv]
  have hB : ∀ t ∈ Icc α β, ‖h' t‖ ≤ b / u ^ 3 := by
    intro t ht
    have := rpow_sq_neg hu0 (hreg t ht).1 (3 / 2) (by norm_num)
    rw [show -(2 * (3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast] at this
    calc ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ)) := hb t ht
      _ ≤ b * (u ^ 3)⁻¹ := mul_le_mul_of_nonneg_left this hb0
      _ = b / u ^ 3 := by rw [div_eq_mul_inv]
  have hibp := ibp_bound hαβ (fun t ht => ph_deriv lam n (hpos t ht)) (fun t ht => dph_deriv lam n (hpos t ht))
    (ddph_cont n (by linarith)) hne hd hc
  refine hibp.trans ?_
  have hbd : ∀ t ∈ Icc α β, ‖h t‖ / |dph lam n t| ≤ 4 * a := by
    intro t ht
    rw [div_le_iff₀ (abs_pos.mpr (hne t ht))]
    calc ‖h t‖ ≤ a / u := hA t ht
      _ = 4 * a * (1 / (4 * u)) := by field_simp
      _ ≤ 4 * a * ((n : ℝ) / (4 * u)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_right hnr (by positivity)
      _ ≤ 4 * a * |dph lam n t| := mul_le_mul_of_nonneg_left (hlow' t ht) (by linarith)
  have hint : ∫ t in α..β, (‖h' t‖ / |dph lam n t| + ‖h t‖ * |ddph n t| / (dph lam n t) ^ 2) ≤
      ∫ t in α..β, (4 * b / u ^ 2 + 16 * a * u * (1 / (t - c) ^ 2)) := by
    have hne2 : ∀ t ∈ Icc α β, t - c ≠ 0 := fun t ht h0 => by
      have := hdist t ht; rw [h0, abs_zero] at this; linarith
    refine intervalIntegral.integral_mono_on hαβ ?_ ?_ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hαβ (ContinuousOn.add ?_ ?_)
      · exact (continuous_norm.comp_continuousOn hc).div (continuous_abs.comp_continuousOn
          (fun t ht => (dph_deriv lam n (hpos t ht)).continuousAt.continuousWithinAt))
          (fun t ht => abs_ne_zero.mpr (hne t ht))
      · exact ((continuous_norm.comp_continuousOn (fun t ht => (hd t ht).continuousAt.continuousWithinAt)).mul
          (continuous_abs.comp_continuousOn (ddph_cont n (by linarith)))).div
          (ContinuousOn.pow (f := dph lam n) (show ContinuousOn (dph lam n) (Icc α β) from
            fun t ht => (dph_deriv lam n (hpos t ht)).continuousAt.continuousWithinAt) 2)
          (fun t ht => pow_ne_zero _ (hne t ht))
    · refine ContinuousOn.intervalIntegrable_of_Icc hαβ (continuousOn_const.add (continuousOn_const.mul ?_))
      exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun t ht => pow_ne_zero _ (hne2 t ht))
    · intro t ht
      have ht0 := hpos t ht
      have hL' := hlow' t ht
      have hL := hlow t ht
      have habs : 0 < |dph lam n t| := abs_pos.mpr (hne t ht)
      have h1 : ‖h' t‖ / |dph lam n t| ≤ 4 * b / u ^ 2 := by
        rw [div_le_iff₀ habs]
        calc ‖h' t‖ ≤ b / u ^ 3 := hB t ht
          _ = 4 * b / u ^ 2 * (1 / (4 * u)) := by field_simp
          _ ≤ 4 * b / u ^ 2 * ((n : ℝ) / (4 * u)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right hnr (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by positivity)
      have h2 : ‖h t‖ * |ddph n t| / (dph lam n t) ^ 2 ≤ 16 * a * u * (1 / (t - c) ^ 2) := by
        have hD : 0 < (t - c) ^ 2 := by
          rw [← sq_abs]; exact pow_pos (lt_of_lt_of_le hu0 (hdist t ht)) 2
        have hsq : ((n : ℝ) * |t - c| / (4 * u ^ 2)) ^ 2 ≤ (dph lam n t) ^ 2 := by
          rw [← sq_abs (dph lam n t)]; exact pow_le_pow_left₀ (by positivity) hL 2
        have hLpos : 0 < ((n : ℝ) * |t - c| / (4 * u ^ 2)) ^ 2 := by
          have : 0 < |t - c| := lt_of_lt_of_le hu0 (hdist t ht)
          positivity
        have hdd : |ddph n t| ≤ (n : ℝ) / u ^ 2 := by
          unfold ddph; rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos ht0]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hreg t ht).1
        calc ‖h t‖ * |ddph n t| / (dph lam n t) ^ 2
            ≤ ‖h t‖ * |ddph n t| / ((n : ℝ) * |t - c| / (4 * u ^ 2)) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) hLpos hsq
          _ ≤ (a / u) * ((n : ℝ) / u ^ 2) / ((n : ℝ) * |t - c| / (4 * u ^ 2)) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hLpos.le
              exact mul_le_mul (hA t ht) hdd (abs_nonneg _) (by positivity)
          _ = 16 * a * u / ((n : ℝ) * (t - c) ^ 2) := by
              simp only [div_pow, mul_pow, sq_abs]; field_simp; ring
          _ ≤ 16 * a * u * (1 / (t - c) ^ 2) := by
              rw [mul_one_div]
              apply div_le_div_of_nonneg_left (by positivity) hD
              nlinarith
      linarith
  have hlen : β - α ≤ 3 * u ^ 2 := by
    have h1 := (hreg α ⟨le_rfl, hαβ⟩).1
    have h2 := (hreg β ⟨hαβ, le_rfl⟩).2
    linarith
  have hfin : ∫ t in α..β, (4 * b / u ^ 2 + 16 * a * u * (1 / (t - c) ^ 2)) ≤ 12 * b + 16 * a := by
    have hne2 : ∀ t ∈ Icc α β, t - c ≠ 0 := fun t ht h0 => by
      have := hdist t ht; rw [h0, abs_zero] at this; linarith
    have hint2 : IntervalIntegrable (fun t : ℝ => 16 * a * u * (1 / (t - c) ^ 2)) volume α β :=
      (continuousOn_const.mul (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun t ht => pow_ne_zero _ (hne2 t ht)))).intervalIntegrable_of_Icc hαβ
    rw [intervalIntegral.integral_add intervalIntegrable_const hint2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    have hI := int_inv_sq_le hαβ hu0 hside
    have e1 : (β - α) • (4 * b / u ^ 2) ≤ 12 * b := by
      rw [smul_eq_mul]
      calc (β - α) * (4 * b / u ^ 2) ≤ 3 * u ^ 2 * (4 * b / u ^ 2) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = 12 * b := by field_simp; ring
    have e2 : 16 * a * u * ∫ t in α..β, 1 / (t - c) ^ 2 ≤ 16 * a := by
      calc 16 * a * u * ∫ t in α..β, 1 / (t - c) ^ 2 ≤ 16 * a * u * (1 / u) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = 16 * a := by field_simp
    linarith
  have h1 := hbd α ⟨le_rfl, hαβ⟩
  have h2 := hbd β ⟨hαβ, le_rfl⟩
  linarith

/-- The middle piece: length `≤ 2u`, `t ≥ u²`. -/
private lemma piece_mid {lam a α β u : ℝ} {n : ℕ} (hu : 0 < u) (hαβ : α ≤ β) {h : ℝ → ℂ}
    (ha : ∀ t ∈ Icc α β, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)))
    (hreg : ∀ t ∈ Icc α β, u ^ 2 ≤ t) (hlen : β - α ≤ 2 * u) :
    ‖∫ t in α..β, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 2 * a := by
  have ha0 : 0 ≤ a := by
    have := (norm_nonneg _).trans (ha α ⟨le_rfl, hαβ⟩)
    have hα : 0 < α := lt_of_lt_of_le (by positivity) (hreg α ⟨le_rfl, hαβ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hα _)
  have hb : ∀ t ∈ Set.uIoc α β, ‖Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ a / u := by
    intro t ht
    rw [uIoc_of_le hαβ] at ht
    have ht' : t ∈ Icc α β := ⟨ht.1.le, ht.2⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have := rpow_sq_neg hu (hreg t ht') (1 / 2) (by norm_num)
    rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one] at this
    calc ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)) := ha t ht'
      _ ≤ a * u⁻¹ := mul_le_mul_of_nonneg_left this ha0
      _ = a / u := by rw [div_eq_mul_inv]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [abs_of_nonneg (by linarith)]
  calc a / u * (β - α) ≤ a / u * (2 * u) := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 2 * a := by field_simp

/-- A short piece: length `≤ L`, `t ≥ 1`. -/
private lemma piece_short {lam a α β L : ℝ} {n : ℕ} (hα : 1 ≤ α) (hαβ : α ≤ β) {h : ℝ → ℂ}
    (ha : ∀ t ∈ Icc α β, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ))) (hlen : β - α ≤ L) :
    ‖∫ t in α..β, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ L * a := by
  have ha0 : 0 ≤ a := by
    have := (norm_nonneg _).trans (ha α ⟨le_rfl, hαβ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  have hb : ∀ t ∈ Set.uIoc α β, ‖Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ a := by
    intro t ht
    rw [uIoc_of_le hαβ] at ht
    have ht' : t ∈ Icc α β := ⟨ht.1.le, ht.2⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)) := ha t ht'
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left (rpow_half_le_one (by linarith [ht'.1])) ha0
      _ = a := mul_one a
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- Clamp to `[t₁, T]`. -/
private noncomputable def cl (t₁ T x : ℝ) : ℝ := max t₁ (min T x)

private lemma cl_mono {t₁ T x y : ℝ} (h : x ≤ y) : cl t₁ T x ≤ cl t₁ T y :=
  max_le_max le_rfl (min_le_min le_rfl h)

private lemma cl_ge (t₁ T x : ℝ) : t₁ ≤ cl t₁ T x := le_max_left _ _

private lemma cl_le {t₁ T : ℝ} (hT : t₁ ≤ T) (x : ℝ) : cl t₁ T x ≤ T := max_le hT (min_le_left _ _)

private lemma cl_self_left {t₁ T : ℝ} (hT : t₁ ≤ T) : cl t₁ T t₁ = t₁ := by
  unfold cl; rw [min_eq_right hT, max_self]

private lemma cl_self_right {t₁ T : ℝ} (hT : t₁ ≤ T) : cl t₁ T T = T := by
  unfold cl; rw [min_self, max_eq_right hT]

private lemma cl_lip {t₁ T x y : ℝ} (hT : t₁ ≤ T) (h : x ≤ y) : cl t₁ T y - cl t₁ T x ≤ y - x := by
  unfold cl
  rcases le_total y t₁ with h1 | h1
  · rw [max_eq_left (le_trans (min_le_right _ _) h1), max_eq_left (le_trans (min_le_right _ _) (le_trans h h1))]
    linarith
  rcases le_total x T with h2 | h2
  · rcases le_total y T with h3 | h3
    · rw [min_eq_right h3, min_eq_right h2, max_eq_right h1]
      rcases le_total x t₁ with h4 | h4
      · rw [max_eq_left h4]; linarith
      · rw [max_eq_right h4]
    · rw [min_eq_left h3, min_eq_right h2, max_eq_right hT]
      rcases le_total x t₁ with h4 | h4
      · rw [max_eq_left h4]; linarith
      · rw [max_eq_right h4]; linarith
  · rw [min_eq_left (le_trans h2 h), min_eq_left h2]; linarith

private lemma cl_between {t₁ T x y t : ℝ} (hT : t₁ ≤ T) (hlt : cl t₁ T x < cl t₁ T y)
    (ht : t ∈ Icc (cl t₁ T x) (cl t₁ T y)) : x ≤ t ∧ t ≤ y := by
  constructor
  · by_contra hx
    push Not at hx
    have hxT : T < x := by
      by_contra hxT; push Not at hxT
      have : cl t₁ T x ≥ x := le_trans (le_of_eq (min_eq_right hxT).symm) (le_max_right _ _)
      linarith [ht.1]
    have h1 : cl t₁ T x = T := by unfold cl; rw [min_eq_left hxT.le, max_eq_right hT]
    linarith [cl_le hT y]
  · by_contra hy
    push Not at hy
    have hyt : y < t₁ := by
      by_contra hyt; push Not at hyt
      have : cl t₁ T y ≤ y := by
        unfold cl; rw [max_le_iff]; exact ⟨hyt, min_le_right _ _⟩
      linarith [ht.2]
    have h1 : cl t₁ T y = t₁ := by unfold cl; rw [max_eq_left (le_trans (min_le_right _ _) hyt.le)]
    linarith [cl_ge t₁ T x]

end P246iVdc

open P246iVdc in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_vdc (n : ℕ) (hn : 1 ≤ n) (lam a b t₁ T : ℝ) (ht₁ : 1 ≤ t₁) (hT : t₁ ≤ T) (h h' : ℝ → ℂ)
    (hd : ∀ t ∈ Set.Icc t₁ T, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Set.Icc t₁ T))
    (ha : ∀ t ∈ Set.Icc t₁ T, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)))
    (hb : ∀ t ∈ Set.Icc t₁ T, ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ))) :
    ‖∫ t in t₁..T, Complex.exp ((((lam * t - (n : ℝ) * (t * Real.log t - t)) : ℝ) : ℂ) * Complex.I) * h t‖ ≤
      1000 * (a + b) := by
  show ‖∫ t in t₁..T, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ _
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha0 : 0 ≤ a := by
    have := (norm_nonneg _).trans (ha t₁ ⟨le_rfl, hT⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  have hb0 : 0 ≤ b := by
    have := (norm_nonneg _).trans (hb t₁ ⟨le_rfl, hT⟩)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by linarith) _)
  -- the stationary point
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = Real.exp (lam / n) := ⟨_, rfl⟩
  have ht₀pos : 0 < t₀ := by rw [ht₀]; exact Real.exp_pos _
  have hdph : ∀ t : ℝ, 0 < t → dph lam n t = (n : ℝ) * Real.log (t₀ / t) := by
    intro t ht
    unfold dph
    rw [Real.log_div ht₀pos.ne' ht.ne', ht₀, Real.log_exp]
    field_simp
  have hfar_lo : ∀ t : ℝ, 0 < t → t ≤ t₀ / 2 → (n : ℝ) * Real.log 2 ≤ |dph lam n t| := by
    intro t ht h2
    rw [hdph t ht]
    have h3 : 2 ≤ t₀ / t := by rw [le_div_iff₀ ht]; linarith
    have h4 : Real.log 2 ≤ Real.log (t₀ / t) := Real.log_le_log (by norm_num) h3
    have h5 : 0 ≤ (n : ℝ) * Real.log (t₀ / t) := mul_nonneg hn0.le (le_trans (Real.log_nonneg (by norm_num)) h4)
    rw [abs_of_nonneg h5]
    exact mul_le_mul_of_nonneg_left h4 hn0.le
  have hfar_hi : ∀ t : ℝ, 2 * t₀ ≤ t → (n : ℝ) * Real.log 2 ≤ |dph lam n t| := by
    intro t h2
    have ht : 0 < t := by linarith
    rw [hdph t ht, Real.log_div ht₀pos.ne' ht.ne']
    have h4 : Real.log 2 ≤ Real.log t - Real.log t₀ := by
      rw [← Real.log_div ht.ne' ht₀pos.ne']
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ht₀pos]; linarith)
    rw [abs_of_nonpos (by nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)])]
    nlinarith
  have hnear : ∀ t : ℝ, t₀ / 2 ≤ t → t ≤ 2 * t₀ → (n : ℝ) * |t - t₀| / (2 * t₀) ≤ |dph lam n t| := by
    intro t h1 h2
    have ht : 0 < t := by linarith
    rw [hdph t ht]
    rcases le_total t t₀ with h3 | h3
    · have hl := Real.one_sub_inv_le_log_of_pos (show 0 < t₀ / t by positivity)
      rw [inv_div] at hl
      have hlog0 : 0 ≤ Real.log (t₀ / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
      rw [abs_of_nonneg (mul_nonneg hn0.le hlog0), abs_of_nonpos (by linarith)]
      have : (t₀ - t) / (2 * t₀) ≤ 1 - t / t₀ := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
      calc (n : ℝ) * -(t - t₀) / (2 * t₀) = (n : ℝ) * ((t₀ - t) / (2 * t₀)) := by ring
        _ ≤ (n : ℝ) * (1 - t / t₀) := mul_le_mul_of_nonneg_left this hn0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hn0.le
    · have hl := Real.one_sub_inv_le_log_of_pos (show 0 < t / t₀ by positivity)
      rw [inv_div] at hl
      have hneg : Real.log (t₀ / t) = -Real.log (t / t₀) := by
        rw [← Real.log_inv, inv_div]
      have hlog0 : 0 ≤ Real.log (t / t₀) := Real.log_nonneg (by rw [le_div_iff₀ ht₀pos]; linarith)
      rw [hneg, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hn0.le hlog0), abs_of_nonneg (by linarith)]
      have : (t - t₀) / (2 * t₀) ≤ 1 - t₀ / t := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 - t₀ / t = (t - t₀) / t := by field_simp
        rw [this, div_mul_eq_mul_div, le_div_iff₀ ht]
        nlinarith
      calc (n : ℝ) * (t - t₀) / (2 * t₀) = (n : ℝ) * ((t - t₀) / (2 * t₀)) := by ring
        _ ≤ (n : ℝ) * (1 - t₀ / t) := mul_le_mul_of_nonneg_left this hn0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hn0.le
  -- the integrand and the pieces
  have hcont : ContinuousOn (fun t => Complex.exp ((ph lam n t : ℂ) * I) * h t) (Icc t₁ T) := by
    refine ContinuousOn.mul ?_ (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    refine Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn ?_).mul
      continuousOn_const)
    exact fun t ht => (ph_deriv lam n (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hII : ∀ p q : ℝ, t₁ ≤ p → p ≤ q → q ≤ T →
      IntervalIntegrable (fun t => Complex.exp ((ph lam n t : ℂ) * I) * h t) volume p q :=
    fun p q hp hpq hq => (hcont.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hsub : ∀ p q : ℝ, t₁ ≤ p → q ≤ T → Icc p q ⊆ Icc t₁ T := fun p q hp hq => Icc_subset_Icc hp hq
  -- a generic piece estimate on `[cl x, cl y]`
  have hpiece : ∀ x y : ℝ, x ≤ y → ∀ B : ℝ, 0 ≤ B →
      (∀ p q : ℝ, t₁ ≤ p → p < q → q ≤ T → (∀ t ∈ Icc p q, x ≤ t ∧ t ≤ y) →
        ‖∫ t in p..q, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ B) →
      ‖∫ t in (cl t₁ T x)..(cl t₁ T y), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ B := by
    intro x y hxy B hB hbound
    rcases (cl_mono (t₁ := t₁) (T := T) hxy).eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]; exact hB
    · exact hbound _ _ (cl_ge _ _ _) hlt (cl_le hT _) (fun t ht => cl_between hT hlt ht)
  have hfar1 : ∀ p q : ℝ, t₁ ≤ p → p < q → q ≤ T → (∀ t ∈ Icc p q, t ≤ t₀ / 2) →
      ‖∫ t in p..q, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 12 * a + 4 * b :=
    fun p q hp hpq hq hreg => piece_far hn (by linarith) hpq.le (fun t ht => hd t (hsub p q hp hq ht))
      (hc.mono (hsub p q hp hq)) (fun t ht => ha t (hsub p q hp hq ht)) (fun t ht => hb t (hsub p q hp hq ht))
      (fun t ht => hfar_lo t (by linarith [ht.1]) (hreg t ht))
  have hfar2 : ∀ p q : ℝ, t₁ ≤ p → p < q → q ≤ T → (∀ t ∈ Icc p q, 2 * t₀ ≤ t) →
      ‖∫ t in p..q, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 12 * a + 4 * b :=
    fun p q hp hpq hq hreg => piece_far hn (by linarith) hpq.le (fun t ht => hd t (hsub p q hp hq ht))
      (hc.mono (hsub p q hp hq)) (fun t ht => ha t (hsub p q hp hq ht)) (fun t ht => hb t (hsub p q hp hq ht))
      (fun t ht => hfar_hi t (hreg t ht))
  have hB1 : 0 ≤ 12 * a + 4 * b := by linarith
  have hsplit : ∀ x y : ℝ, x ≤ y → ∫ t in t₁..T, Complex.exp ((ph lam n t : ℂ) * I) * h t =
      (∫ t in t₁..(cl t₁ T x), Complex.exp ((ph lam n t : ℂ) * I) * h t) +
      (∫ t in (cl t₁ T x)..(cl t₁ T y), Complex.exp ((ph lam n t : ℂ) * I) * h t) +
      ∫ t in (cl t₁ T y)..T, Complex.exp ((ph lam n t : ℂ) * I) * h t := by
    intro x y hxy
    rw [intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl (cl_ge _ _ _) (cl_le hT _))
        (hII _ _ (cl_ge _ _ _) (cl_mono hxy) (cl_le hT _)),
      intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl (cl_ge _ _ _) (cl_le hT _))
        (hII _ _ (cl_ge _ _ _) (cl_le hT _) le_rfl)]
  -- the first and last pieces
  have hP0 : ∀ x : ℝ, (∀ t, t ≤ x → t ≤ t₀ / 2) →
      ‖∫ t in t₁..(cl t₁ T x), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 12 * a + 4 * b := by
    intro x hx
    rcases lt_or_ge x t₁ with hxt | hxt
    · have : cl t₁ T x = t₁ := by unfold cl; rw [max_eq_left (le_trans (min_le_right _ _) hxt.le)]
      rw [this, intervalIntegral.integral_same, norm_zero]; exact hB1
    · rw [show (t₁ : ℝ) = cl t₁ T t₁ from (cl_self_left hT).symm]
      rw [cl_self_left hT]
      have := hpiece t₁ x hxt (12 * a + 4 * b) hB1 (fun p q hp hpq hq hreg =>
        hfar1 p q hp hpq hq (fun t ht => hx t (hreg t ht).2))
      rwa [cl_self_left hT] at this
  have hP4 : ∀ y : ℝ, (∀ t, y ≤ t → 2 * t₀ ≤ t) →
      ‖∫ t in (cl t₁ T y)..T, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ ≤ 12 * a + 4 * b := by
    intro y hy
    rcases lt_or_ge T y with hyT | hyT
    · have : cl t₁ T y = T := by unfold cl; rw [min_eq_left hyT.le, max_eq_right hT]
      rw [this, intervalIntegral.integral_same, norm_zero]; exact hB1
    · have := hpiece y T hyT (12 * a + 4 * b) hB1 (fun p q hp hpq hq hreg =>
        hfar2 p q hp hpq hq (fun t ht => hy t (hreg t ht).1))
      rwa [cl_self_right hT] at this
  by_cases hsmall : t₀ < 2
  · -- short middle region
    rw [hsplit (t₀ / 2) (2 * t₀) (by linarith)]
    have h0 := hP0 (t₀ / 2) (fun t ht => ht)
    have h4 := hP4 (2 * t₀) (fun t ht => ht)
    have hm := hpiece (t₀ / 2) (2 * t₀) (by linarith) (3 * a) (by linarith) (fun p q hp hpq hq hreg =>
      piece_short (L := 3) (by linarith) hpq.le (fun t ht => ha t (hsub p q hp hq ht)) (by
        have h1 := (hreg p ⟨le_rfl, hpq.le⟩).1
        have h2 := (hreg q ⟨hpq.le, le_rfl⟩).2
        linarith))
    calc _ ≤ ‖∫ t in t₁..(cl t₁ T (t₀ / 2)), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ +
          ‖∫ t in (cl t₁ T (t₀ / 2))..(cl t₁ T (2 * t₀)), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ +
          ‖∫ t in (cl t₁ T (2 * t₀))..T, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (12 * a + 4 * b) + 3 * a + (12 * a + 4 * b) := add_le_add (add_le_add h0 hm) h4
      _ ≤ _ := by linarith
  · push Not at hsmall
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt (t₀ / 2) := ⟨_, rfl⟩
    have hu2 : u ^ 2 = t₀ / 2 := by rw [hu]; exact Real.sq_sqrt (by linarith)
    have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
    have hu1 : 1 ≤ u := by nlinarith
    have htc : t₀ = 2 * u ^ 2 := by rw [hu2]; ring
    have h4u : 2 * t₀ = 4 * u ^ 2 := by rw [htc]; ring
    have hx12 : u ^ 2 ≤ 2 * u ^ 2 - u := by nlinarith
    have hx34 : 2 * u ^ 2 + u ≤ 4 * u ^ 2 := by nlinarith
    -- five pieces
    have hq : ∀ x, t₁ ≤ cl t₁ T x ∧ cl t₁ T x ≤ T := fun x => ⟨cl_ge _ _ _, cl_le hT _⟩
    have hsplit5 : ∫ t in t₁..T, Complex.exp ((ph lam n t : ℂ) * I) * h t =
        (∫ t in t₁..(cl t₁ T (u ^ 2)), Complex.exp ((ph lam n t : ℂ) * I) * h t) +
        (∫ t in (cl t₁ T (u ^ 2))..(cl t₁ T (2 * u ^ 2 - u)), Complex.exp ((ph lam n t : ℂ) * I) * h t) +
        (∫ t in (cl t₁ T (2 * u ^ 2 - u))..(cl t₁ T (2 * u ^ 2 + u)), Complex.exp ((ph lam n t : ℂ) * I) * h t) +
        (∫ t in (cl t₁ T (2 * u ^ 2 + u))..(cl t₁ T (4 * u ^ 2)), Complex.exp ((ph lam n t : ℂ) * I) * h t) +
        ∫ t in (cl t₁ T (4 * u ^ 2))..T, Complex.exp ((ph lam n t : ℂ) * I) * h t := by
      have m1 := cl_mono (t₁ := t₁) (T := T) hx12
      have m2 := cl_mono (t₁ := t₁) (T := T) (show 2 * u ^ 2 - u ≤ 2 * u ^ 2 + u by linarith)
      have m3 := cl_mono (t₁ := t₁) (T := T) hx34
      rw [intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl (hq _).1 (hq _).2)
          (hII _ _ (hq _).1 m1 (hq _).2),
        intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl (le_trans (hq _).1 m1) (hq _).2)
          (hII _ _ (hq _).1 m2 (hq _).2),
        intervalIntegral.integral_add_adjacent_intervals
          (hII _ _ le_rfl (le_trans (hq _).1 (le_trans m1 m2)) (hq _).2) (hII _ _ (hq _).1 m3 (hq _).2),
        intervalIntegral.integral_add_adjacent_intervals
          (hII _ _ le_rfl (le_trans (hq _).1 (le_trans m1 (le_trans m2 m3))) (hq _).2)
          (hII _ _ (hq _).1 (hq _).2 le_rfl)]
    rw [hsplit5]
    have h0 := hP0 (u ^ 2) (fun t ht => by rw [htc]; nlinarith)
    have h4 := hP4 (4 * u ^ 2) (fun t ht => by rw [h4u]; exact ht)
    have hn1 := hpiece (u ^ 2) (2 * u ^ 2 - u) hx12 (24 * a + 12 * b) (by linarith)
      (fun p q hp hpq hq' hreg => piece_near hn (c := t₀) hu1 (by linarith) hpq.le
        (fun t ht => hd t (hsub p q hp hq' ht)) (hc.mono (hsub p q hp hq'))
        (fun t ht => ha t (hsub p q hp hq' ht)) (fun t ht => hb t (hsub p q hp hq' ht))
        (fun t ht => ⟨(hreg t ht).1, by linarith [(hreg t ht).2]⟩)
        (Or.inr (fun t ht => by rw [htc]; exact (hreg t ht).2))
        (fun t ht => by
          rw [show 4 * u ^ 2 = 2 * t₀ by rw [h4u]]
          exact hnear t (by rw [htc]; nlinarith [(hreg t ht).1]) (by rw [h4u]; linarith [(hreg t ht).2])))
    have hn3 := hpiece (2 * u ^ 2 + u) (4 * u ^ 2) hx34 (24 * a + 12 * b) (by linarith)
      (fun p q hp hpq hq' hreg => piece_near hn (c := t₀) hu1 (by linarith) hpq.le
        (fun t ht => hd t (hsub p q hp hq' ht)) (hc.mono (hsub p q hp hq'))
        (fun t ht => ha t (hsub p q hp hq' ht)) (fun t ht => hb t (hsub p q hp hq' ht))
        (fun t ht => ⟨by nlinarith [(hreg t ht).1], (hreg t ht).2⟩)
        (Or.inl (fun t ht => by rw [htc]; exact (hreg t ht).1))
        (fun t ht => by
          rw [show 4 * u ^ 2 = 2 * t₀ by rw [h4u]]
          exact hnear t (by rw [htc]; nlinarith [(hreg t ht).1]) (by rw [h4u]; exact (hreg t ht).2)))
    have hm := hpiece (2 * u ^ 2 - u) (2 * u ^ 2 + u) (by linarith) (2 * a) (by linarith)
      (fun p q hp hpq hq' hreg => piece_mid (u := u) (by linarith) hpq.le (fun t ht => ha t (hsub p q hp hq' ht))
        (fun t ht => by linarith [(hreg t ht).1, hx12]) (by
          have h1 := (hreg p ⟨le_rfl, hpq.le⟩).1
          have h2 := (hreg q ⟨hpq.le, le_rfl⟩).2
          linarith))
    calc _ ≤ ‖∫ t in t₁..(cl t₁ T (u ^ 2)), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ +
          ‖∫ t in (cl t₁ T (u ^ 2))..(cl t₁ T (2 * u ^ 2 - u)), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ +
          ‖∫ t in (cl t₁ T (2 * u ^ 2 - u))..(cl t₁ T (2 * u ^ 2 + u)), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ +
          ‖∫ t in (cl t₁ T (2 * u ^ 2 + u))..(cl t₁ T (4 * u ^ 2)), Complex.exp ((ph lam n t : ℂ) * I) * h t‖ +
          ‖∫ t in (cl t₁ T (4 * u ^ 2))..T, Complex.exp ((ph lam n t : ℂ) * I) * h t‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (12 * a + 4 * b) + (24 * a + 12 * b) + 2 * a + (24 * a + 12 * b) + (12 * a + 4 * b) :=
          add_le_add (add_le_add (add_le_add (add_le_add h0 hn1) hm) hn3) h4
      _ ≤ _ := by linarith
