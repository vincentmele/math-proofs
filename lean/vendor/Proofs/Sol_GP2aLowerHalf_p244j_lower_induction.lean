/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244j_lower_induction`, Prove2Me theorem 9ab0370a-14a5-53d9-84a9-f1d9c0e77169
  https://prove2.me/theorems/9ab0370a-14a5-53d9-84a9-f1d9c0e77169
Submission 2656702d-3dcb-4d32-bd9b-23b0d3c8d36e by vincentmele,
  submitted 2026-12-27 13:33 UTC, accepted 2026-12-27 13:36 UTC.
Statement by vincentmele, published 2026-12-27 13:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244j_lower_induction`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244j_theta_lower
import Theorems.Thm_GP2aLowerHalf_p244j_powersmooth_recursion

namespace GP2aLowerHalf

open Real Finset

private lemma p244jli_ppp_le (n : ℕ) (hn : 1 ≤ n) : primePowerPart n ≤ n := by
  unfold primePowerPart
  apply max_le hn
  apply Finset.sup_le
  intro p _
  exact Nat.ordProj_le p (by omega)

/-- For `1 ≤ t ≤ y`: `Ψ*(t, y) ≥ t/2`. -/
private lemma p244jli_base (t y : ℝ) (ht : 1 ≤ t) (hty : t ≤ y) : t / 2 ≤ (PsiStar t y : ℝ) := by
  unfold PsiStar
  have hall : ((Finset.Icc 1 ⌊t⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y) = Finset.Icc 1 ⌊t⌋₊ := by
    apply Finset.filter_true_of_mem
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : (primePowerPart n : ℝ) ≤ n := by exact_mod_cast p244jli_ppp_le n hn.1
    have h2 : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith)).1 hn.2
    linarith
  rw [hall, Nat.card_Icc, Nat.add_sub_cancel]
  have h1 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have h2 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 ht
  linarith

private lemma p244jli_phi_lb (δ' B v : ℝ) (hv : 0 ≤ v) (hδ0 : 0 ≤ δ') (hδ1 : δ' ≤ 1) (hB : 0 ≤ B) :
    -2 ≤ (1 + δ') * v * Real.log v + B * v := by
  have h : v - 1 ≤ v * Real.log v := by
    rcases hv.lt_or_eq with hv0 | hv0
    · have := Real.one_sub_inv_le_log_of_pos hv0
      have h2 : v * (1 - v⁻¹) ≤ v * Real.log v := mul_le_mul_of_nonneg_left this hv
      rw [mul_sub, mul_inv_cancel₀ hv0.ne', mul_one] at h2
      linarith
    · subst hv0; simp
  nlinarith

/-- Chord bound: `φ(v − s) ≤ (v − s) ((1+δ') log v + B)`. -/
private lemma p244jli_chord (δ' B v s : ℝ) (hs : 0 ≤ s) (hsv : s ≤ v) (hv : 0 < v) (hδ : 0 ≤ 1 + δ') :
    (1 + δ') * (v - s) * Real.log (v - s) + B * (v - s) ≤ (v - s) * ((1 + δ') * Real.log v + B) := by
  rcases (sub_nonneg.2 hsv).lt_or_eq with h | h
  · have : Real.log (v - s) ≤ Real.log v := Real.log_le_log h (by linarith)
    have h2 : (v - s) * Real.log (v - s) ≤ (v - s) * Real.log v := mul_le_mul_of_nonneg_left this h.le
    nlinarith
  · rw [← h]; simp

/-- Choice of `B`: `K λ v ≤ e^λ` with `λ = (1+δ') log v + B`, for every `v ≥ 1`. -/
private lemma p244jli_Bchoice (δ' K B v : ℝ) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) (hK : 0 ≤ K)
    (hB : 4 * K / δ' + 2 * K + 1 ≤ B) (hv : 1 ≤ v) :
    K * ((1 + δ') * Real.log v + B) * v ≤ Real.exp ((1 + δ') * Real.log v + B) := by
  have hv0 : 0 < v := by linarith
  have hlv : 0 ≤ Real.log v := Real.log_nonneg hv
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 4 * K / δ' := by positivity
    linarith
  -- e^B ≥ K (2/δ' + B)
  have heB : K * (2 / δ' + B) ≤ Real.exp B := by
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ B)
    have h1 : 2 * K / δ' + K + 1 / 2 ≤ B / 2 := by
      have : 4 * K / δ' / 2 = 2 * K / δ' := by ring
      linarith
    have h2 : B * (2 * K / δ' + K) ≤ B ^ 2 / 2 := by nlinarith
    have h3 : 2 * K / δ' ≤ B * (2 * K / δ') := by
      have : 0 ≤ 2 * K / δ' := by positivity
      nlinarith
    have h4 : K * (2 / δ' + B) = 2 * K / δ' + K * B := by field_simp
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = δ' * Real.log v := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hlogv : Real.log v = X / δ' := by rw [hX]; field_simp
  have heX : 1 + X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hexp : Real.exp ((1 + δ') * Real.log v + B) = v * (Real.exp X * Real.exp B) := by
    have : (1 + δ') * Real.log v + B = Real.log v + (X + B) := by rw [hX]; ring
    rw [this, Real.exp_add, Real.exp_log hv0, Real.exp_add]
  rw [hexp]
  have hlam : (1 + δ') * Real.log v + B ≤ 2 * X / δ' + B := by
    rw [hlogv]
    have : (1 + δ') * (X / δ') ≤ 2 * (X / δ') := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * (X / δ') = 2 * X / δ' := by ring
    linarith
  have hmain : K * (2 * X / δ' + B) ≤ Real.exp X * Real.exp B := by
    have h1 : (1 + X) * (K * (2 / δ' + B)) ≤ Real.exp X * Real.exp B :=
      mul_le_mul heX heB (by positivity) (Real.exp_pos _).le
    have h2 : K * (2 * X / δ' + B) ≤ (1 + X) * (K * (2 / δ' + B)) := by
      have h3 : K * (2 * X / δ' + B) = K * B + X * (K * (2 / δ')) := by ring
      have h4 : (1 + X) * (K * (2 / δ' + B)) = K * (2 / δ') + K * B + X * (K * (2 / δ')) + X * K * B := by
        ring
      rw [h3, h4]
      have : 0 ≤ K * (2 / δ') := by positivity
      have : 0 ≤ X * K * B := by positivity
      linarith
    linarith
  calc K * ((1 + δ') * Real.log v + B) * v ≤ K * (2 * X / δ' + B) * v := by
        apply mul_le_mul_of_nonneg_right _ hv0.le
        exact mul_le_mul_of_nonneg_left hlam hK
    _ ≤ (Real.exp X * Real.exp B) * v := mul_le_mul_of_nonneg_right hmain hv0.le
    _ = v * (Real.exp X * Real.exp B) := by ring

/-- The weighted prime sum over `(y e^{-w}, y]`. -/
private lemma p244jli_psum (y z lam w : ℝ) (hL : 0 < Real.log y) (hw : 5 ≤ w)
    (hy8 : 100000000 ≤ y * Real.exp (-w)) (hz : z ≤ y * Real.exp (-w)) (hlam : 0 ≤ lam) :
    Real.exp (lam - lam * w / Real.log y) * (w / 20) ≤
      ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime,
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) := by
  have hy0 : 0 < y := by
    rcases le_or_gt y 0 with h | h
    · have : y * Real.exp (-w) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      linarith
    · exact h
  have hlow := p244j_theta_lower y w hw hy8
  have hsub : (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime := by
    apply Finset.filter_subset_filter
    exact Finset.Ioc_subset_Ioc_left (Nat.floor_le_floor hz)
  have hlogyw : Real.log (y * Real.exp (-w)) = Real.log y - w := by
    rw [Real.log_mul hy0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hpt : ∀ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime,
      Real.exp (lam - lam * w / Real.log y) * (Real.log p / p) ≤
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpw : y * Real.exp (-w) < p := (Nat.floor_lt (by positivity)).1 hp.1.1
    have hlp : Real.log y - w ≤ Real.log p := by
      rw [← hlogyw]; exact Real.log_le_log (by positivity) hpw.le
    have hp0 : 0 ≤ Real.log p / p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)) (Nat.cast_nonneg _)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hp0
    apply Real.exp_le_exp.2
    rw [show lam - lam * w / Real.log y = lam * (Real.log y - w) / Real.log y by field_simp]
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul_of_nonneg_left hlp hlam
  calc Real.exp (lam - lam * w / Real.log y) * (w / 20)
      ≤ Real.exp (lam - lam * w / Real.log y) *
          ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p :=
        mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    _ = ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime,
          Real.exp (lam - lam * w / Real.log y) * (Real.log p / p) := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime,
          Real.log p / p * Real.exp (lam * Real.log p / Real.log y) := Finset.sum_le_sum hpt
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have hpr := (Finset.mem_filter.1 hp).2
        exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
          (Nat.cast_nonneg _)) (Real.exp_pos _).le

/-- The prime sum is at least `2 v log y`. -/
private lemma p244jli_psum2 (θ₀ y lam v : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hy0 : 0 < y) (hL : 0 < Real.log y)
    (hθL : 19 ≤ θ₀ * Real.log y) (h1θL : 5 ≤ (1 - θ₀) * Real.log y)
    (hlamθ : 1 ≤ (1 - θ₀) * lam) (hlam3 : lam ≤ 3 * Real.log y) (hv : 0 ≤ v)
    (hK : 40 * Real.exp 15 * lam * v ≤ Real.exp lam) :
    2 * v * Real.log y ≤ ∑ p ∈ (Finset.Ioc ⌊y ^ θ₀⌋₊ ⌊y⌋₊).filter Nat.Prime,
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) := by
  set L := Real.log y with hLdef
  have hlam0 : 0 < lam := by
    by_contra h; push Not at h; nlinarith
  have hyθ : y ^ θ₀ = Real.exp (θ₀ * L) := by rw [Real.rpow_def_of_pos hy0, hLdef, mul_comm]
  have hyexp : ∀ w : ℝ, y * Real.exp (-w) = Real.exp (L - w) := by
    intro w; rw [sub_eq_add_neg, Real.exp_add, hLdef, Real.exp_log hy0]
  have he19 : (100000000 : ℝ) ≤ Real.exp 19 := by
    have h := Real.add_one_le_exp 1
    have h2 : Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (100000000 : ℝ) ≤ 2.7 ^ 19 := by norm_num
      _ ≤ Real.exp 1 ^ 19 := pow_le_pow_left₀ (by norm_num) h3 19
  rcases le_or_gt 5 (L / lam) with hA | hB
  · -- w = L / λ
    have hw : L / lam ≤ (1 - θ₀) * L := by
      rw [div_le_iff₀ hlam0]; nlinarith
    have hyw : Real.exp (θ₀ * L) ≤ y * Real.exp (-(L / lam)) := by
      rw [hyexp]; apply Real.exp_le_exp.2; linarith
    have hps := p244jli_psum y (y ^ θ₀) lam (L / lam) hL hA
      (le_trans (he19.trans (Real.exp_le_exp.2 hθL)) hyw) (by rw [hyθ]; exact hyw) hlam0.le
    have hsimp : lam - lam * (L / lam) / L = lam - 1 := by field_simp
    rw [hsimp] at hps
    refine le_trans ?_ hps
    have hexp1 : Real.exp lam = Real.exp (lam - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; ring_nf
    have he : Real.exp 1 ≤ Real.exp 15 := Real.exp_le_exp.2 (by norm_num)
    rw [show Real.exp (lam - 1) * (L / lam / 20) = Real.exp (lam - 1) * L / (20 * lam) by ring,
      le_div_iff₀ (by positivity)]
    have h2 : 40 * Real.exp 1 * lam * v ≤ Real.exp (lam - 1) * Real.exp 1 := by
      rw [← hexp1]
      refine le_trans ?_ hK
      have : 0 ≤ lam * v := by positivity
      nlinarith
    have h3 : 40 * lam * v ≤ Real.exp (lam - 1) := by
      have := Real.exp_pos 1
      nlinarith
    nlinarith
  · -- w = 5
    have hyw : Real.exp (θ₀ * L) ≤ y * Real.exp (-5) := by
      rw [hyexp]; apply Real.exp_le_exp.2; linarith
    have hps := p244jli_psum y (y ^ θ₀) lam 5 hL le_rfl
      (le_trans (he19.trans (Real.exp_le_exp.2 hθL)) hyw) (by rw [hyθ]; exact hyw) hlam0.le
    refine le_trans ?_ hps
    have hL5 : L < 5 * lam := by rw [div_lt_iff₀ hlam0] at hB; linarith
    have h15 : lam - 15 ≤ lam - lam * 5 / L := by
      have : lam * 5 / L ≤ 15 := by rw [div_le_iff₀ hL]; linarith
      linarith
    have hexp15 : Real.exp lam = Real.exp (lam - 15) * Real.exp 15 := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 40 * lam * v ≤ Real.exp (lam - 15) := by
      have h := hK
      rw [hexp15] at h
      have := Real.exp_pos 15
      nlinarith
    have h3 : Real.exp (lam - 15) ≤ Real.exp (lam - lam * 5 / L) := Real.exp_le_exp.2 h15
    have : 0 ≤ v := hv
    nlinarith

private lemma p244jli_floor_lt (t d : ℝ) (ht : 2 ≤ t) (hd : 2 ≤ d) : ⌊t / d⌋₊ < ⌊t⌋₊ := by
  have h1 : (⌊t / d⌋₊ : ℝ) ≤ t / d := Nat.floor_le (by positivity)
  have h2 : t / d ≤ t / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd
  have h3 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have : (⌊t / d⌋₊ : ℝ) < ⌊t⌋₊ := by linarith
  exact_mod_cast this

/-- The inductive bound at `t/p`. -/
private lemma p244jli_term (θ₀ δ' B y t v : ℝ) (N p : ℕ) (hL : 0 < Real.log y) (hδ : 0 ≤ 1 + δ')
    (ht1 : 1 ≤ t) (hv : v = Real.log t / Real.log y) (hv1 : 1 < v) (hflt : ⌊t⌋₊ ≤ N + 1)
    (hπ : 3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ))
    (hpr : p.Prime) (hpy : (p : ℝ) ≤ y)
    (ih : ∀ t' : ℝ, ⌊t'⌋₊ ≤ N → 1 ≤ t' →
      3 * (Real.log t' / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t' * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t' / Real.log y) *
        Real.log (Real.log t' / Real.log y) + B * (Real.log t' / Real.log y))) ≤ (PsiStar t' y : ℝ)) :
    t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * v * Real.log v + B * v)) / p *
        Real.exp (((1 + δ') * Real.log v + B) * (Real.log p / Real.log y)) ≤
      (PsiStar (t / p) y : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le hp0 hpy
  have ht0 : 0 < t := by linarith
  have hlogt : Real.log y < Real.log t := by
    rw [hv, lt_div_iff₀ hL] at hv1; linarith
  have hty : y < t := (Real.log_lt_log_iff hy0 ht0).1 hlogt
  have ht2 : 2 ≤ t := by linarith
  have htp1 : 1 ≤ t / p := by rw [le_div_iff₀ hp0]; linarith
  have hfl : ⌊t / p⌋₊ ≤ N := by have := p244jli_floor_lt t p ht2 hp2; omega
  have hlogtp : Real.log (t / p) = Real.log t - Real.log p := Real.log_div ht0.ne' hp0.ne'
  have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hπ' : 3 * (Real.log (t / p) / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) := by
    refine le_trans ?_ hπ
    have : Real.log (t / p) / Real.log 2 ≤ Real.log t / Real.log 2 :=
      div_le_div_of_nonneg_right (by rw [hlogtp]; linarith) (Real.log_pos (by norm_num)).le
    linarith
  have hih := ih (t / p) hfl htp1 hπ'
  have hs0 : 0 ≤ Real.log p / Real.log y := div_nonneg hlp0 hL.le
  have hw : Real.log (t / p) / Real.log y = v - Real.log p / Real.log y := by
    rw [hlogtp, hv]; ring
  have hsv : Real.log p / Real.log y ≤ v := by
    rw [hv]; apply div_le_div_of_nonneg_right _ hL.le
    have : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
    linarith
  have hch := p244jli_chord δ' B v (Real.log p / Real.log y) hs0 hsv (by linarith) hδ
  rw [hw] at hih
  have hexp : Real.exp (-((1 + δ') * v * Real.log v + B * v)) *
      Real.exp (((1 + δ') * Real.log v + B) * (Real.log p / Real.log y)) ≤
      Real.exp (-((1 + δ') * (v - Real.log p / Real.log y) * Real.log (v - Real.log p / Real.log y) +
        B * (v - Real.log p / Real.log y))) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  calc t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * v * Real.log v + B * v)) / p *
        Real.exp (((1 + δ') * Real.log v + B) * (Real.log p / Real.log y))
      = t / p * Real.exp (-2) / 2 * (Real.exp (-((1 + δ') * v * Real.log v + B * v)) *
        Real.exp (((1 + δ') * Real.log v + B) * (Real.log p / Real.log y))) := by ring
    _ ≤ t / p * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (v - Real.log p / Real.log y) *
          Real.log (v - Real.log p / Real.log y) + B * (v - Real.log p / Real.log y))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ _ := hih

/-- Facts about `y ≥ exp(19/θ₀ + 5/(1−θ₀) + B)`. -/
private lemma p244jli_consts (θ₀ B y : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hB : 0 < B)
    (hy : Real.exp (19 / θ₀ + 5 / (1 - θ₀) + B) ≤ y) :
    0 < y ∧ 1 ≤ y ∧ 0 < Real.log y ∧ 19 ≤ θ₀ * Real.log y ∧ 5 ≤ (1 - θ₀) * Real.log y ∧
      B ≤ Real.log y := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hL : 19 / θ₀ + 5 / (1 - θ₀) + B ≤ Real.log y := by
    rw [← Real.exp_le_exp, Real.exp_log hy0]; exact hy
  have h1 : 0 < 19 / θ₀ := by positivity
  have h2 : 0 < 5 / (1 - θ₀) := div_pos (by norm_num) (by linarith)
  have hLpos : 0 < Real.log y := by linarith
  refine ⟨hy0, ?_, hLpos, ?_, ?_, by linarith⟩
  · have : (0 : ℝ) ≤ Real.log y := hLpos.le
    rw [← Real.exp_log hy0]; exact Real.one_le_exp this
  · have : 19 / θ₀ ≤ Real.log y := by linarith
    rw [div_le_iff₀ hθ0] at this; linarith
  · have : 5 / (1 - θ₀) ≤ Real.log y := by linarith
    rw [div_le_iff₀ (by linarith)] at this; linarith

/-- The induction step for `v > 1`. -/
private lemma p244jli_step (θ₀ δ' B y t : ℝ) (N : ℕ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1)
    (hBdef : B = 4 * (40 * Real.exp 15) / δ' + 2 * (40 * Real.exp 15) + 1 + 1 / (1 - θ₀))
    (hy : Real.exp (19 / θ₀ + 5 / (1 - θ₀) + B) ≤ y) (ht1 : 1 ≤ t) (hflt : ⌊t⌋₊ ≤ N + 1)
    (hπ : 3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ))
    (hv1 : 1 < Real.log t / Real.log y)
    (ih : ∀ t' : ℝ, ⌊t'⌋₊ ≤ N → 1 ≤ t' →
      3 * (Real.log t' / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t' * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t' / Real.log y) *
        Real.log (Real.log t' / Real.log y) + B * (Real.log t' / Real.log y))) ≤ (PsiStar t' y : ℝ)) :
    t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
        Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ (PsiStar t y : ℝ) := by
  have hK0 : 0 ≤ 40 * Real.exp 15 := by positivity
  have hB1 : 4 * (40 * Real.exp 15) / δ' + 2 * (40 * Real.exp 15) + 1 ≤ B := by
    rw [hBdef]; have : 0 < 1 / (1 - θ₀) := div_pos one_pos (by linarith); linarith
  have hBθ : 1 / (1 - θ₀) ≤ B := by
    rw [hBdef]; have : 0 ≤ 4 * (40 * Real.exp 15) / δ' := by positivity
    linarith
  have hBpos : 0 < B := lt_of_lt_of_le (div_pos one_pos (by linarith)) hBθ
  obtain ⟨hy0, hy1, hL, hθL, h1θL, hBL⟩ := p244jli_consts θ₀ B y hθ0 hθ1 hBpos hy
  set v := Real.log t / Real.log y with hv
  set lam := (1 + δ') * Real.log v + B with hlam
  have hv0 : 0 < v := by linarith
  have hlv : 0 ≤ Real.log v := Real.log_nonneg hv1.le
  have ht0 : 0 < t := by linarith
  have hlogt : Real.log t = v * Real.log y := by rw [hv]; field_simp
  -- λ ≤ 3 log y: from the π-condition, log t ≤ y
  have hπle : (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) ≤ y + 1 := by
    have h1 : Nat.primeCounting ⌊y ^ θ₀⌋₊ ≤ ⌊y ^ θ₀⌋₊ + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (⌊y ^ θ₀⌋₊ : ℝ) ≤ y ^ θ₀ := Nat.floor_le (by positivity)
    have h3 : y ^ θ₀ ≤ y := by
      calc y ^ θ₀ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hθ1.le
        _ = y := Real.rpow_one y
    have h4 : (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) ≤ ⌊y ^ θ₀⌋₊ + 1 := by exact_mod_cast h1
    linarith
  have hlogt_y : Real.log t ≤ y := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 3 * (Real.log t / Real.log 2) ≤ y := by linarith
    have h2 : Real.log t / Real.log 2 ≤ y / 3 := by linarith
    rw [div_le_iff₀ hl2] at h2
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have : 0 ≤ Real.log t := Real.log_nonneg ht1
    nlinarith
  have hvy : v ≤ y := by
    rw [hv, div_le_iff₀ hL]
    have : 1 ≤ Real.log y := by linarith
    nlinarith
  have hlvL : Real.log v ≤ Real.log y := Real.log_le_log hv0 hvy
  have hlam3 : lam ≤ 3 * Real.log y := by rw [hlam]; nlinarith
  have hlamθ : 1 ≤ (1 - θ₀) * lam := by
    have h1 : 1 / (1 - θ₀) ≤ lam := by rw [hlam]; nlinarith
    rw [div_le_iff₀ (by linarith)] at h1; linarith
  have hKv := p244jli_Bchoice δ' (40 * Real.exp 15) B v hδ0 hδ1 hK0 hB1 hv1.le
  rw [← hlam] at hKv
  have hps := p244jli_psum2 θ₀ y lam v hθ0 hθ1 hy0 hL hθL h1θL hlamθ hlam3 hv0.le (by linarith)
  have hrec := p244j_powersmooth_recursion y (y ^ θ₀) t hy1 ht1 hπ
  set F := t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * v * Real.log v + B * v)) with hF
  have hF0 : 0 ≤ F := by positivity
  have hterm : ∀ p ∈ (Finset.Ioc ⌊y ^ θ₀⌋₊ ⌊y⌋₊).filter Nat.Prime,
      Real.log p * (F / p * Real.exp (lam * (Real.log p / Real.log y))) ≤
        Real.log p * (PsiStar (t / p) y : ℝ) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).1 hp.1.2
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le))
    exact p244jli_term θ₀ δ' B y t v N p hL (by linarith) ht1 hv hv1 hflt hπ hp.2 hpy ih
  have hsum : F * (2 * v * Real.log y) ≤
      ∑ p ∈ (Finset.Ioc ⌊y ^ θ₀⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p * (PsiStar (t / p) y : ℝ) := by
    calc F * (2 * v * Real.log y)
        ≤ F * ∑ p ∈ (Finset.Ioc ⌊y ^ θ₀⌋₊ ⌊y⌋₊).filter Nat.Prime,
            Real.log p / p * Real.exp (lam * Real.log p / Real.log y) :=
          mul_le_mul_of_nonneg_left hps hF0
      _ = ∑ p ∈ (Finset.Ioc ⌊y ^ θ₀⌋₊ ⌊y⌋₊).filter Nat.Prime,
            Real.log p * (F / p * Real.exp (lam * (Real.log p / Real.log y))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
          rw [mul_div_assoc lam]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  rw [hlogt] at hrec
  have hvL : 0 < v * Real.log y := by positivity
  have : F * (v * Real.log y) ≤ (PsiStar t y : ℝ) * (v * Real.log y) := by nlinarith
  exact le_of_mul_le_mul_right this hvL

/-- The induction on `⌊t⌋₊`. -/
private lemma p244jli_core (θ₀ δ' B y : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hBdef : B = 4 * (40 * Real.exp 15) / δ' + 2 * (40 * Real.exp 15) + 1 + 1 / (1 - θ₀))
    (hy : Real.exp (19 / θ₀ + 5 / (1 - θ₀) + B) ≤ y) :
    ∀ N : ℕ, ∀ t : ℝ, ⌊t⌋₊ ≤ N → 1 ≤ t →
      3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
        Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ (PsiStar t y : ℝ) := by
  have hBpos : 0 < B := by
    rw [hBdef]; have : 0 < 1 / (1 - θ₀) := div_pos one_pos (by linarith)
    have : 0 ≤ 4 * (40 * Real.exp 15) / δ' := by positivity
    have : 0 ≤ 2 * (40 * Real.exp 15) := by positivity
    linarith
  obtain ⟨hy0, hy1, hL, _, _, _⟩ := p244jli_consts θ₀ B y hθ0 hθ1 hBpos hy
  intro N
  induction N with
  | zero =>
    intro t ht h1 _
    have : 1 ≤ ⌊t⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
    omega
  | succ N ih =>
    intro t ht h1 hπ
    by_cases hv1 : Real.log t / Real.log y ≤ 1
    · have hty : t ≤ y := by
        have : Real.log t ≤ Real.log y := by rwa [div_le_one hL] at hv1
        exact (Real.log_le_log_iff (by linarith) hy0).1 this
      have hb := p244jli_base t y h1 hty
      have hv0 : 0 ≤ Real.log t / Real.log y := div_nonneg (Real.log_nonneg h1) hL.le
      have hφ := p244jli_phi_lb δ' B _ hv0 hδ0.le hδ1 hBpos.le
      have hE : Real.exp (-2) * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
          Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ 1 := by
        rw [← Real.exp_add]; apply Real.exp_le_one_iff.2; linarith
      calc t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
            Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y)))
          = t / 2 * (Real.exp (-2) * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
            Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y)))) := by ring
        _ ≤ t / 2 * 1 := mul_le_mul_of_nonneg_left hE (by linarith)
        _ ≤ _ := by rw [mul_one]; exact hb
    · push Not at hv1
      exact p244jli_step θ₀ δ' B y t N hθ0 hθ1 hδ0 hδ1 hBdef hy h1 ht hπ hv1 ih

private lemma p244jli_main (θ₀ δ' : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ B y₀ : ℝ, 0 < B ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t →
      3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
        Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ (PsiStar t y : ℝ) := by
  set B := 4 * (40 * Real.exp 15) / δ' + 2 * (40 * Real.exp 15) + 1 + 1 / (1 - θ₀) with hBdef
  have hBpos : 0 < B := by
    rw [hBdef]; have : 0 < 1 / (1 - θ₀) := div_pos one_pos (by linarith)
    have : 0 ≤ 4 * (40 * Real.exp 15) / δ' := by positivity
    have : 0 ≤ 2 * (40 * Real.exp 15) := by positivity
    linarith
  refine ⟨B, Real.exp (19 / θ₀ + 5 / (1 - θ₀) + B), hBpos, ?_⟩
  intro y t hy ht hπ
  exact p244jli_core θ₀ δ' B y hθ0 hθ1 hδ0 hδ1 hBdef hy ⌊t⌋₊ t le_rfl ht hπ

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244j_lower_induction (θ₀ δ' : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ B y₀ : ℝ, 0 < B ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t →
      3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
        Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ (PsiStar t y : ℝ) :=
  p244jli_main θ₀ δ' hθ0 hθ1 hδ0 hδ1
