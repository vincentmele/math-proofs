/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.large_scales_admissible`, Prove2Me theorem 4a926558-9af0-5a05-8f62-0966ee70a916
  https://prove2.me/theorems/4a926558-9af0-5a05-8f62-0966ee70a916
Submission 3c8da822-26a5-4b2b-b715-b449bf31ce7f by vincentmele,
  submitted 2026-12-27 01:53 UTC, accepted 2026-12-27 02:01 UTC.
Statement by vincentmele, published 2026-12-26 21:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:01 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_large_scales_admissible`;
  24 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_lcmUpTo_facts

open Filter Topology

namespace GP2aLowerHalf

/-- A Chebyshev constant, from Mathlib's explicit bound `π(x) ≤ log 4 · x / log √x + √x`. -/
private theorem p244c_cheb : ∃ Cπ : ℝ, 1 ≤ Cπ ∧
    ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t := by
  refine ⟨6, by norm_num, fun t ht => ?_⟩
  have ht1 : 1 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  have hlogs : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt (by linarith)
  have h := Chebyshev.pi_le_log4_mul_div ht1
  rw [hlogs] at h
  -- log 4 ≤ 1.3863
  have hl4 : Real.log 4 ≤ 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hl4' : Real.log 4 * t / (Real.log t / 2) ≤ 2.7726 * t / Real.log t := by
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlt.le
    nlinarith [show (0:ℝ) < t by linarith]
  -- √t ≤ 2 t / log t
  have hlogle : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have hsq2 : Real.sqrt t ≤ 2 * t / Real.log t := by
    rw [le_div_iff₀ hlt]
    nlinarith
  calc (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Real.log 4 * t / (Real.log t / 2) + Real.sqrt t := h
    _ ≤ 2.7726 * t / Real.log t + 2 * t / Real.log t := add_le_add hl4' hsq2
    _ ≤ 6 * t / Real.log t := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hlt.le; linarith

private theorem p244c_exp_dom (M s b : ℝ) (hb : 0 < b) : ∀ᶠ l : ℝ in atTop, M * l ^ s ≤ Real.exp (b * l) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb
  have hδ : (0 : ℝ) < 1 / (|M| + 1) := by positivity
  filter_upwards [h.eventually (Iio_mem_nhds hδ), eventually_gt_atTop 0] with l hl hl0
  have hpos : 0 < Real.exp (b * l) := Real.exp_pos _
  have h1 : l ^ s * Real.exp (-b * l) < 1 / (|M| + 1) := hl
  have h2 : Real.exp (-b * l) * Real.exp (b * l) = 1 := by rw [← Real.exp_add]; simp
  have h3 : l ^ s < Real.exp (b * l) / (|M| + 1) := by
    have := mul_lt_mul_of_pos_right h1 hpos
    have e : l ^ s * Real.exp (-b * l) * Real.exp (b * l) = l ^ s := by
      rw [mul_assoc, h2, mul_one]
    rw [e] at this
    calc l ^ s < 1 / (|M| + 1) * Real.exp (b * l) := this
      _ = Real.exp (b * l) / (|M| + 1) := by ring
  have h4 : (|M| + 1) * l ^ s ≤ Real.exp (b * l) := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < |M| + 1)).1 h3
    linarith
  have hlp : 0 ≤ l ^ s := Real.rpow_nonneg hl0.le _
  nlinarith [le_abs_self M]

private theorem p244c_pow_dom (M a b : ℝ) (hab : a < b) :
    ∀ᶠ l : ℝ in atTop, M * l ^ a ≤ l ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually (eventually_ge_atTop M)
  filter_upwards [h, eventually_gt_atTop 0] with l hl hl0
  have : l ^ b = l ^ (b - a) * l ^ a := by
    rw [← Real.rpow_add hl0]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl0.le _)


private theorem p244c_mem_pool {B Y : ℝ} {p : ℕ} (h : p ∈ pool B Y) :
    p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ lcmUpTo (smoothY B Y) := by
  unfold pool supply at h
  simp only [Finset.mem_filter] at h
  exact h.2

private theorem p244c_L_dvd (B Y : ℝ) : Lpool B Y ∣ lcmUpTo (smoothY B Y) :=
  Finset.lcm_dvd fun _ hp => (p244c_mem_pool hp).2.2.2

private theorem p244c_L_pos (B Y : ℝ) : 0 < Lpool B Y :=
  Nat.pos_of_dvd_of_pos (p244c_L_dvd B Y) (Nat.lcmUpto_pos _)

private theorem p244c_gamma_pos (B : ℝ) (hB : 2 < B) : 0 < gammaB B := by
  unfold gammaB
  have : 1 / B < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hB
  linarith

private theorem p244c_gamma_eq (B : ℝ) : 1 - 1 / B = 1 / 2 + 4 * gammaB B := by
  unfold gammaB; ring

private theorem p244c_eta (B Y : ℝ) (hY : 0 < Y) :
    etaY B Y = Real.exp (-(gammaB B * Real.log Y)) := by
  unfold etaY
  rw [Real.rpow_def_of_pos hY]
  congr 1
  ring

private theorem p244c_rpow (Y p : ℝ) (hY : 0 < Y) : Y ^ p = Real.exp (p * Real.log Y) := by
  rw [Real.rpow_def_of_pos hY, mul_comm]

private theorem p244c_card_le (B Y : ℝ) (hY : 1 ≤ Y) : (Npool B Y : ℝ) ≤ Y := by
  have h : Npool B Y ≤ ⌊Y⌋₊ := by
    calc Npool B Y = (pool B Y).card := rfl
      _ ≤ (Finset.Icc 1 ⌊Y⌋₊).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hpp, _, hle, _⟩ := p244c_mem_pool hp
        exact Finset.mem_Icc.2 ⟨hpp.one_lt.le, Nat.le_floor hle⟩
      _ = ⌊Y⌋₊ := by simp
  calc (Npool B Y : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast h
    _ ≤ Y := Nat.floor_le (by linarith)

private theorem p244c_log4500 : Real.log 4500 < 9 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (4500 : ℝ) < (2.7182818283 : ℝ) ^ 9 := by norm_num
    _ < Real.exp 1 ^ 9 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)

private theorem p244c_kappa_le (B Y : ℝ) (hY : 1 ≤ Y) (hK : Kexc B Y ≤ 15 * Y) :
    (kappa B Y : ℝ) ≤ 6 * Real.log Y + 55 := by
  have hK1 : 1 ≤ Kplus B Y := le_max_right _ _
  have hKp : Kplus B Y ≤ 15 * Y := max_le hK (by linarith)
  have h1 : Real.log (300 * Kplus B Y) ≤ Real.log 4500 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 := p244c_log4500
  unfold kappa
  have := Nat.ceil_lt_add_one (a := 6 * Real.log (300 * Kplus B Y))
    (by have := Real.log_nonneg (show (1:ℝ) ≤ 300 * Kplus B Y by linarith); linarith)
  linarith

private theorem p244c_facts (B ε Cπ : ℝ) (hB : 2 < B) (hε₀ : 0 < ε) (hCπ : 1 ≤ Cπ)
    (hCheb : ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t)
    (hVS : VS B) :
    ∃ Y₀ : ℝ, 1 < Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      55 ≤ Real.log Y ∧
      Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) ≤ (Npool B Y : ℝ) ∧
      Real.exp ((1 - 1 / B - ε / 4) * Real.log Y) ≤ (Npool B Y : ℝ) ∧
      (Npool B Y : ℝ) ≤ Y ∧
      (kappa B Y : ℝ) ≤ 7 * Real.log Y ∧
      Real.log (Dmod B Y) ≤ Cπ * smoothY B Y + 7 * Real.log Y ^ 2 := by
  have hg := p244c_gamma_pos B hB
  have hc : 0 < min (gammaB B) (ε / 4) := lt_min hg (by linarith)
  obtain ⟨Yc, hYc⟩ := hVS _ hc
  refine ⟨max (Real.exp 55) Yc, lt_of_lt_of_le (by have := Real.add_one_le_exp (55:ℝ); linarith)
    (le_max_left _ _), fun Y hY => ?_⟩
  have hY55 : Real.exp 55 ≤ Y := (le_max_left _ _).trans hY
  have hYYc : Yc ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 < Y := lt_of_lt_of_le (by have := Real.add_one_le_exp (55:ℝ); linarith) hY55
  have hYpos : 0 < Y := by linarith
  have hl55 : 55 ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).2 hY55
  have hN : Y ^ (1 - 1 / B - min (gammaB B) (ε / 4)) ≤ (Npool B Y : ℝ) := hYc Y hYYc
  rw [p244c_rpow Y _ hYpos] at hN
  have hcg : min (gammaB B) (ε / 4) ≤ gammaB B := min_le_left _ _
  have hce : min (gammaB B) (ε / 4) ≤ ε / 4 := min_le_right _ _
  have hge := p244c_gamma_eq B
  have hN1 : Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) ≤ (Npool B Y : ℝ) :=
    le_trans (Real.exp_le_exp.2 (by nlinarith)) hN
  have hN2 : Real.exp ((1 - 1 / B - ε / 4) * Real.log Y) ≤ (Npool B Y : ℝ) :=
    le_trans (Real.exp_le_exp.2 (by nlinarith)) hN
  have hNY := p244c_card_le B Y hY1.le
  have hη : etaY B Y = Real.exp (-(gammaB B * Real.log Y)) := p244c_eta B Y hYpos
  have hK : Kexc B Y ≤ 15 * Y := by
    unfold Kexc
    apply div_le_self (by linarith)
    have h1 : 1 ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) := by
      have h2 : etaY B Y ^ 2 * Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) = Real.exp
          ((1 / 2 + gammaB B) * Real.log Y) := by
        rw [hη, pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : 1 ≤ Real.exp ((1 / 2 + gammaB B) * Real.log Y) := by
        rw [Real.one_le_exp_iff]; positivity
      calc (1 : ℝ) ≤ _ := h3
        _ = _ := h2.symm
        _ ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) := by gcongr
    nlinarith
  have hκ := p244c_kappa_le B Y hY1.le hK
  refine ⟨hl55, hN1, hN2, hNY, by linarith, ?_⟩
  have hκ0 : (0 : ℝ) ≤ kappa B Y := by positivity
  have hy2 : 2 ≤ smoothY B Y := by
    unfold smoothY
    calc (2 : ℝ) ≤ Real.log Y ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ Real.log Y ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h1 := lcmUpTo_facts.2.2 Cπ hCπ hCheb (smoothY B Y) hy2
  have h2 : Real.log (Lpool B Y : ℝ) ≤ Real.log (lcmUpTo (smoothY B Y) : ℝ) :=
    Real.log_le_log (by exact_mod_cast p244c_L_pos B Y)
      (Nat.cast_le.2 (Nat.le_of_dvd (Nat.lcmUpto_pos _) (p244c_L_dvd B Y)))
  have hYk : (0 : ℝ) < Y ^ kappa B Y := pow_pos hYpos _
  have hL1 : (0 : ℝ) < Lpool B Y := by exact_mod_cast p244c_L_pos B Y
  unfold Dmod
  rw [Real.log_mul hL1.ne' hYk.ne', Real.log_pow]
  have : (kappa B Y : ℝ) * Real.log Y ≤ 7 * Real.log Y * Real.log Y := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [h1.1, h1.2]


private theorem p244c_exp2 : Real.exp 2 ≤ 7.4 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  linarith [show (2.7182818286 : ℝ) ^ 2 < 7.4 by norm_num]

private theorem p244c_basic (B Y : ℝ) (hYpos : 0 < Y) (hl0 : 0 ≤ Real.log Y)
    (hg : 0 < gammaB B) (hγ4 : 4 ≤ gammaB B * Real.log Y)
    (hN1 : Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) ≤ (Npool B Y : ℝ)) :
    0 < etaY B Y ∧ etaY B Y ≤ 1 / 4 ∧ (1 : ℝ) ≤ Npool B Y ∧
    Real.exp (gammaB B * Real.log Y) ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) ∧
    Real.exp ((1 / 2 + gammaB B) * Real.log Y) ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) := by
  have hη : etaY B Y = Real.exp (-(gammaB B * Real.log Y)) := p244c_eta B Y hYpos
  have hE2 : Real.exp ((1 / 2 + gammaB B) * Real.log Y) ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) := by
    have h2 : etaY B Y ^ 2 * Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) =
        Real.exp ((1 / 2 + gammaB B) * Real.log Y) := by
      rw [hη, pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← h2]; gcongr
  refine ⟨by rw [hη]; exact Real.exp_pos _, ?_, ?_, ?_, hE2⟩
  · rw [hη]
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
    calc Real.exp (-(gammaB B * Real.log Y)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  · refine le_trans ?_ hN1
    rw [Real.one_le_exp_iff]; positivity
  · exact le_trans (Real.exp_le_exp.2 (by nlinarith)) hE2

private theorem p244c_arith_U2 (l η N κ E : ℝ) (hl : 55 ≤ l) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hκ : κ ≤ 7 * l) (hE : E ≤ η ^ 2 * N) (hN0 : 0 ≤ N) (hQ2 : 21 * l ≤ E) :
    3 * κ ≤ η * N := by
  have h1 : η ^ 2 * N ≤ η * N := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - η) (mul_nonneg hη0.le hN0)]
  linarith

private theorem p244c_arith_U4 (l η N κ n' E Rp Rm : ℝ) (hl : 55 ≤ l) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hN0 : 0 ≤ N) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 7 * l) (hE : E ≤ η ^ 2 * N) (hU2 : 3 * κ ≤ η * N)
    (hnP : n' = N - 3 * κ) (hRp0 : 0 < Rp) (hQ4a : 16 * l ≤ Rm) (hQ4b : 4 / 3 * Rp ≤ E)
    (hQ4c : 700 * (l * Rp) ≤ E) (hQ4d : Rp ^ 2 ≤ E) :
    3 / 4 * N ≤ n' ∧ 2 * κ ≤ Rm ∧ Rp ≤ η * n' ∧ 12 * κ * Rp ≤ 0.18 * n' ∧
      Rp ^ 2 ≤ 5 * η ^ 2 * n' := by
  have h1 : η ^ 2 * N ≤ η * N := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - η) (mul_nonneg hη0.le hN0)]
  have h2 : η * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hη4 hN0
  have hn34 : 3 / 4 * N ≤ n' := by rw [hnP]; linarith
  have hηn : η * (3 / 4 * N) ≤ η * n' := mul_le_mul_of_nonneg_left hn34 hη0.le
  have h3 : η ^ 2 * (3 / 4 * N) ≤ η ^ 2 * n' := mul_le_mul_of_nonneg_left hn34 (by positivity)
  have hηN : η ^ 2 * N ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right hκ hRp0.le
  refine ⟨hn34, by linarith, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

private theorem p244c_arith_U5 (l g κ LD L3 lA lR y Rm Cπ c : ℝ) (hl : 55 ≤ l) (hgl : 4 ≤ g * l)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 7 * l) (hLD : LD ≤ Cπ * y + 7 * l ^ 2) (hc : 0 ≤ c)
    (hy : (2407 + c) * l ^ 2 ≤ y) (hlA : lA ≤ 2400 * l) (hlR : lR ≤ c * l) (hL3 : L3 ≤ 2)
    (hRm : 16 * l ≤ Rm) (hQ5 : (Cπ + 1) * y ≤ g / 4 * (Rm * l)) :
    lA + LD + lR ≤ (3 / 4 * Rm - κ / 2 - 1) * (g * l - L3) := by
  have hll : l ≤ l ^ 2 := by nlinarith
  have hcl : c * l ≤ c * l ^ 2 := mul_le_mul_of_nonneg_left hll hc
  have h1 : lA + LD + lR ≤ (Cπ + 1) * y := by nlinarith
  have hw : Rm / 2 ≤ 3 / 4 * Rm - κ / 2 - 1 := by linarith
  have hs : g * l / 2 ≤ g * l - L3 := by linarith
  have h2 : Rm / 2 * (g * l / 2) ≤ (3 / 4 * Rm - κ / 2 - 1) * (g * l - L3) :=
    mul_le_mul hw hs (by linarith) (by linarith)
  nlinarith

private theorem p244c_arith_U6c (l κ LD l10 lK lR y Rm Cπ c ε : ℝ) (hl : 55 ≤ l)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 7 * l) (hLD : LD ≤ Cπ * y + 7 * l ^ 2) (hc : 0 ≤ c)
    (hy : (2407 + c) * l ^ 2 ≤ y) (h10 : l10 ≤ 10) (hK : lK ≤ κ + 1) (hlR : lR ≤ c * l)
    (hQ6c : (Cπ + 1) * y ≤ ε / 8 * (Rm * l)) :
    l10 + LD + lK + lR ≤ ε / 8 * Rm * l := by
  have hll : l ≤ l ^ 2 := by nlinarith
  have hcl : c * l ≤ c * l ^ 2 := mul_le_mul_of_nonneg_left hll hc
  nlinarith

private theorem p244c_adm_123 (B τ ε C₁ X₀ Cπ Y : ℝ) (hB : 2 < B) (hτ : 0 < τ)
    (hC₁ : 1 ≤ C₁) (hCπ : 1 ≤ Cπ)
    (hX : max X₀ 16 ≤ Y) (hl55 : 55 ≤ Real.log Y) (hγ4 : 4 ≤ gammaB B * Real.log Y)
    (hN1 : Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) ≤ (Npool B Y : ℝ))
    (hκ : (kappa B Y : ℝ) ≤ 7 * Real.log Y)
    (hD : Real.log (Dmod B Y) ≤ Cπ * smoothY B Y + 7 * Real.log Y ^ 2)
    (hQ1 : 2 * Real.log Y ^ B ≤ Real.exp (1 / 2 * Real.log Y))
    (hQ2 : 21 * Real.log Y ≤ Real.exp (gammaB B * Real.log Y))
    (hQ3 : 10 ^ 4 * C₁ * (Cπ + 9) * Real.log Y ^ (B + 2) ≤ Real.exp (gammaB B * Real.log Y))
    (hQ3b : 882 * Real.log Y ^ 3 ≤ Real.exp (Real.log Y))
    (hQ8 : (2407 + 1 / (2 * τ)) * Real.log Y ^ 2 ≤ Real.log Y ^ B) :
    (max X₀ 16 ≤ Y ∧ 3 ≤ gammaB B * Real.log Y ∧ 2 ≤ smoothY B Y ∧ smoothY B Y < Real.sqrt Y) ∧
    (1 ≤ Npool B Y ∧ 3 * (kappa B Y : ℝ) ≤ etaY B Y * (Npool B Y : ℝ)) ∧
    (10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * Dmod B Y) ≤
        etaY B Y ^ 2 * (Npool B Y : ℝ) ∧
      18 * (kappa B Y : ℝ) ^ 2 * Real.log Y ≤ Y) := by
  have hY16 : 16 ≤ Y := (le_max_right _ _).trans hX
  have hYpos : 0 < Y := by linarith
  have hl0 : 0 < Real.log Y := by linarith
  have hg := p244c_gamma_pos B hB
  obtain ⟨hη0, hη4, hN1', hE, hE2⟩ := p244c_basic B Y hYpos hl0.le hg hγ4 hN1
  have hκ0 : (0 : ℝ) ≤ kappa B Y := by positivity
  have hL1 : (1 : ℝ) ≤ Lpool B Y := by exact_mod_cast p244c_L_pos B Y
  have hDpos : 0 < Dmod B Y := by
    unfold Dmod; have : 0 < Y ^ kappa B Y := pow_pos hYpos _; positivity
  have hlB2 : Real.log Y ^ 2 ≤ Real.log Y ^ B := by
    refine le_trans ?_ hQ8
    have : 0 ≤ 1 / (2 * τ) := by positivity
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  have hy2 : 2 ≤ smoothY B Y := by
    unfold smoothY
    calc (2 : ℝ) ≤ Real.log Y ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ Real.log Y ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsqrt : Real.sqrt Y = Real.exp (1 / 2 * Real.log Y) := by
    rw [Real.sqrt_eq_rpow, p244c_rpow Y _ hYpos]
  refine ⟨⟨hX, by linarith, hy2, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsqrt]
    have : 0 < Real.log Y ^ B := Real.rpow_pos_of_pos hl0 _
    unfold smoothY; linarith
  · exact_mod_cast hN1'
  · exact p244c_arith_U2 _ _ _ _ _ hl55 hη0 hη4 hκ hE (by linarith) hQ2
  · -- U3a
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hlog3D : Real.log (3 * Dmod B Y) ≤ (Cπ + 9) * Real.log Y ^ B := by
      rw [Real.log_mul (by norm_num) hDpos.ne']
      have h2B : 2 ≤ Real.log Y ^ B := by unfold smoothY at hy2; exact hy2
      unfold smoothY at hD
      linarith
    have hlogD0 : 0 ≤ Real.log (3 * Dmod B Y) := by
      apply Real.log_nonneg
      have : 1 ≤ Dmod B Y := by
        unfold Dmod
        have hYk : 1 ≤ Y ^ kappa B Y := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    have hl2B : Real.log Y ^ 2 * Real.log Y ^ B = Real.log Y ^ (B + 2) := by
      rw [Real.rpow_add hl0, Real.rpow_two]; ring
    have hsq0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
    have hC0 : 0 ≤ 10 ^ 4 * C₁ := by positivity
    calc 10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * Dmod B Y)
        ≤ 10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * ((Cπ + 9) * Real.log Y ^ B) := by gcongr
      _ = Real.sqrt Y * (10 ^ 4 * C₁ * (Cπ + 9) * Real.log Y ^ (B + 2)) := by
          rw [← hl2B]; ring
      _ ≤ Real.exp (1 / 2 * Real.log Y) * Real.exp (gammaB B * Real.log Y) := by
          rw [hsqrt]; gcongr
      _ = Real.exp ((1 / 2 + gammaB B) * Real.log Y) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) := hE2
  · -- U3b
    have hk2 : (kappa B Y : ℝ) ^ 2 ≤ (7 * Real.log Y) ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    calc 18 * (kappa B Y : ℝ) ^ 2 * Real.log Y ≤ 18 * (7 * Real.log Y) ^ 2 * Real.log Y := by gcongr
      _ = 882 * Real.log Y ^ 3 := by ring
      _ ≤ Real.exp (Real.log Y) := hQ3b
      _ = Y := Real.exp_log hYpos

private theorem p244c_logRp (τ Y : ℝ) (hτ : 0 < τ) (hl0 : 0 < Real.log Y) :
    1 / 2 * Real.log (Rplus τ Y) ≤ 1 / (2 * τ) * Real.log Y := by
  have hlogl : Real.log (Real.log Y) ≤ Real.log Y :=
    (Real.log_le_sub_one_of_pos hl0).trans (by linarith)
  have hlogRp : Real.log (Rplus τ Y) = 1 / τ * Real.log (Real.log Y) := by
    unfold Rplus; exact Real.log_rpow hl0 _
  rw [hlogRp]
  have e : 1 / 2 * (1 / τ * Real.log (Real.log Y)) = 1 / (2 * τ) * Real.log (Real.log Y) := by
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hlogl (by positivity)

private theorem p244c_logA (κ l : ℝ) (hl : 55 ≤ l) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 7 * l) :
    Real.log (40 * Real.exp 2 * (κ + 1)) ≤ 2400 * l := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 40 * Real.exp 2 * (κ + 1) by positivity)
  have he2 := p244c_exp2
  have := mul_le_mul_of_nonneg_right he2 (show 0 ≤ κ + 1 by linarith)
  nlinarith

private theorem p244c_adm_456 (B τ ε Cπ Y : ℝ) (hB : 2 < B) (hτ : 0 < τ) (hε₀ : 0 < ε)
    (hl55 : 55 ≤ Real.log Y) (hγ4 : 4 ≤ gammaB B * Real.log Y)
    (hYpos : 0 < Y)
    (hN1 : Real.exp ((1 / 2 + 3 * gammaB B) * Real.log Y) ≤ (Npool B Y : ℝ))
    (hN2 : Real.exp ((1 - 1 / B - ε / 4) * Real.log Y) ≤ (Npool B Y : ℝ))
    (hκ : (kappa B Y : ℝ) ≤ 7 * Real.log Y)
    (hD : Real.log (Dmod B Y) ≤ Cπ * smoothY B Y + 7 * Real.log Y ^ 2)
    (hQ2 : 21 * Real.log Y ≤ Real.exp (gammaB B * Real.log Y))
    (hQ4a : 16 * Real.log Y ≤ Rminus B τ Y)
    (hQ4b : 4 / 3 * Rplus τ Y ≤ Real.exp (gammaB B * Real.log Y))
    (hQ4c : 700 * (Real.log Y * Rplus τ Y) ≤ Real.exp (gammaB B * Real.log Y))
    (hQ4d : Rplus τ Y ^ 2 ≤ Real.exp (gammaB B * Real.log Y))
    (hQ5 : (Cπ + 1) * Real.log Y ^ B ≤ gammaB B / 4 * (Rminus B τ Y * Real.log Y))
    (hQ6a : 4 / 3 * Rplus τ Y ≤ Real.exp (ε / 4 * Real.log Y))
    (hQ6b : 56 * Real.log Y ≤ ε * Rminus B τ Y)
    (hQ6c : (Cπ + 1) * Real.log Y ^ B ≤ ε / 8 * (Rminus B τ Y * Real.log Y))
    (hQ8 : (2407 + 1 / (2 * τ)) * Real.log Y ^ 2 ≤ Real.log Y ^ B) :
    (2 * (kappa B Y : ℝ) ≤ Rminus B τ Y ∧ Rplus τ Y ≤ etaY B Y * (nPrime B Y : ℝ) ∧
      12 * (kappa B Y : ℝ) * Rplus τ Y ≤ 0.18 * (nPrime B Y : ℝ) ∧
      Rplus τ Y ^ 2 ≤ 5 * etaY B Y ^ 2 * (nPrime B Y : ℝ)) ∧
    (Real.log (40 * Real.exp 2 * ((kappa B Y : ℝ) + 1)) + Real.log (Dmod B Y) +
        1 / 2 * Real.log (Rplus τ Y) ≤
      (3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) * (gammaB B * Real.log Y - Real.log 3)) ∧
    (Rplus τ Y * Y ^ (1 - 1 / B - ε / 2) ≤ (nPrime B Y : ℝ) ∧ 8 * (kappa B Y : ℝ) ≤ ε * Rminus B τ Y ∧
      Real.log (10 * Dmod B Y * ((kappa B Y : ℝ) + 1) * Real.sqrt (Rplus τ Y)) ≤
        ε / 8 * Rminus B τ Y * Real.log Y) := by
  have hl0 : 0 < Real.log Y := by linarith
  have hg := p244c_gamma_pos B hB
  obtain ⟨hη0, hη4, hN1', hE, hE2⟩ := p244c_basic B Y hYpos hl0.le hg hγ4 hN1
  have hκ0 : (0 : ℝ) ≤ kappa B Y := by positivity
  have hN0 : (0 : ℝ) ≤ Npool B Y := by linarith
  have hU2 := p244c_arith_U2 _ _ _ _ _ hl55 hη0 hη4 hκ hE hN0 hQ2
  have hnPN : 3 * kappa B Y ≤ Npool B Y := by
    have h2 : etaY B Y * (Npool B Y : ℝ) ≤ 1 / 4 * (Npool B Y : ℝ) :=
      mul_le_mul_of_nonneg_right hη4 hN0
    have : ((3 * kappa B Y : ℕ) : ℝ) ≤ Npool B Y := by push_cast; linarith
    exact_mod_cast this
  have hnP : (nPrime B Y : ℝ) = (Npool B Y : ℝ) - 3 * (kappa B Y : ℝ) := by
    unfold nPrime; rw [Nat.cast_sub hnPN]; push_cast; ring
  have hRp0 : 0 < Rplus τ Y := Real.rpow_pos_of_pos hl0 _
  obtain ⟨hn34, h4a, h4b, h4c, h4d⟩ := p244c_arith_U4 _ _ _ _ _ _ _ _ hl55 hη0 hη4 hN0 hκ0 hκ hE hU2
    hnP hRp0 hQ4a hQ4b hQ4c hQ4d
  have hc : 0 ≤ 1 / (2 * τ) := by positivity
  have hRp' := p244c_logRp τ Y hτ hl0
  refine ⟨⟨h4a, h4b, h4c, h4d⟩, ?_, ?_, ?_, ?_⟩
  · have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    exact p244c_arith_U5 _ _ _ _ _ _ _ _ _ _ _ hl55 hγ4 hκ0 hκ hD hc hQ8
      (p244c_logA _ _ hl55 hκ0 hκ) hRp' hlog3 (by linarith) hQ5
  · -- U6a
    have hX : Y ^ (1 - 1 / B - ε / 2) = Real.exp ((1 - 1 / B - ε / 2) * Real.log Y) :=
      p244c_rpow Y _ hYpos
    have hsplit : Real.exp ((1 - 1 / B - ε / 4) * Real.log Y) =
        Real.exp ((1 - 1 / B - ε / 2) * Real.log Y) * Real.exp (ε / 4 * Real.log Y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hXpos : 0 < Real.exp ((1 - 1 / B - ε / 2) * Real.log Y) := Real.exp_pos _
    rw [hX]
    calc Rplus τ Y * Real.exp ((1 - 1 / B - ε / 2) * Real.log Y)
        ≤ (3 / 4 * Real.exp (ε / 4 * Real.log Y)) * Real.exp ((1 - 1 / B - ε / 2) * Real.log Y) :=
          mul_le_mul_of_nonneg_right (by linarith) hXpos.le
      _ = 3 / 4 * Real.exp ((1 - 1 / B - ε / 4) * Real.log Y) := by rw [hsplit]; ring
      _ ≤ 3 / 4 * (Npool B Y : ℝ) := by linarith
      _ ≤ (nPrime B Y : ℝ) := hn34
  · linarith
  · -- U6c
    have h10 : Real.log 10 ≤ 10 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num); linarith
    have hK : Real.log ((kappa B Y : ℝ) + 1) ≤ (kappa B Y : ℝ) + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (kappa B Y : ℝ) + 1 by linarith); linarith
    have hDpos : 0 < Dmod B Y := by
      unfold Dmod
      have : 0 < Y ^ kappa B Y := pow_pos hYpos _
      have hL1 : (1 : ℝ) ≤ Lpool B Y := by exact_mod_cast p244c_L_pos B Y
      positivity
    have hsq : 0 < Real.sqrt (Rplus τ Y) := Real.sqrt_pos.2 hRp0
    rw [Real.log_mul (by positivity) hsq.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hDpos.ne', Real.log_sqrt hRp0.le]
    have hlR : Real.log (Rplus τ Y) / 2 ≤ 1 / (2 * τ) * Real.log Y := by linarith
    have := p244c_arith_U6c _ _ _ _ _ _ _ _ _ _ _ hl55 hκ0 hκ hD hc hQ8 h10 hK hlR hQ6c
    exact this

end GP2aLowerHalf

open GP2aLowerHalf Filter

theorem _root_.P2MRelease.sol_GP2aLowerHalf_large_scales_admissible (C₁ X₀ : ℝ) (hC₁ : 1 ≤ C₁) (B τ ε : ℝ) (hB : 2 < B)
    (hτ : 0 < τ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hVS : VS B) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → Admissible C₁ X₀ B τ ε Y := by
  obtain ⟨Cπ, hCπ, hCheb⟩ := p244c_cheb
  obtain ⟨Y₀, hY₀1, hfacts⟩ := p244c_facts B ε Cπ hB hε₀ hCπ hCheb hVS
  have hg := p244c_gamma_pos B hB
  have hB1 : 1 < B - 1 + τ := by linarith
  have e1 := p244c_exp_dom 2 B (1 / 2) (by norm_num)
  have e2 := p244c_exp_dom 21 1 (gammaB B) hg
  have e3 := p244c_exp_dom (10 ^ 4 * C₁ * (Cπ + 9)) (B + 2) (gammaB B) hg
  have e3b := p244c_exp_dom 882 3 1 (by norm_num)
  have e4a := p244c_pow_dom 16 1 (B - 1 + τ) hB1
  have e4b := p244c_exp_dom (4 / 3) (1 / τ) (gammaB B) hg
  have e4c := p244c_exp_dom 700 (1 + 1 / τ) (gammaB B) hg
  have e4d := p244c_exp_dom 1 (2 / τ) (gammaB B) hg
  have e5 := p244c_pow_dom ((Cπ + 1) * (4 / gammaB B)) B (B + τ) (by linarith)
  have e6a := p244c_exp_dom (4 / 3) (1 / τ) (ε / 4) (by linarith)
  have e6b := p244c_pow_dom (56 / ε) 1 (B - 1 + τ) hB1
  have e6c := p244c_pow_dom ((Cπ + 1) * (8 / ε)) B (B + τ) (by linarith)
  have e8 := p244c_pow_dom (2407 + 1 / (2 * τ)) 2 B hB
  have eg := eventually_ge_atTop (4 / gammaB B)
  have e55 := eventually_ge_atTop (55 : ℝ)
  have e0 := eventually_gt_atTop (0 : ℝ)
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e3b.and (e4a.and (e4b.and (e4c.and
    (e4d.and (e5.and (e6a.and (e6b.and (e6c.and (e8.and (eg.and (e55.and e0)))))))))))))))
  refine ⟨max (max Y₀ (Real.exp Λ)) (max X₀ 16), fun Y hY => ?_⟩
  have hYY₀ : Y₀ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hYΛ : Real.exp Λ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hX : max X₀ 16 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by have := le_max_right X₀ 16; linarith [(le_max_right X₀ 16).trans hX]
  have hlΛ : Λ ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).2 hYΛ
  obtain ⟨hl55, hN1, hN2, hNY, hκ, hD⟩ := hfacts Y hYY₀
  obtain ⟨h1, h2, h3, h3b, h4a, h4b, h4c, h4d, h5, h6a, h6b, h6c, h8, hgl, _, hl0⟩ := hΛ _ hlΛ
  have hγ4 : 4 ≤ gammaB B * Real.log Y := by
    have := mul_le_mul_of_nonneg_left hgl hg.le
    rwa [mul_div_cancel₀ _ hg.ne'] at this
  rw [Real.rpow_one] at h2
  have hQ3b : 882 * Real.log Y ^ 3 ≤ Real.exp (Real.log Y) := by
    rw [one_mul] at h3b
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3b
  rw [Real.rpow_one] at h4a
  have hQ4a : 16 * Real.log Y ≤ Rminus B τ Y := h4a
  have hQ4c : 700 * (Real.log Y * Rplus τ Y) ≤ Real.exp (gammaB B * Real.log Y) := by
    have : Real.log Y ^ (1 + 1 / τ) = Real.log Y * Rplus τ Y := by
      rw [Real.rpow_add hl0, Real.rpow_one]; rfl
    rw [this] at h4c; exact h4c
  have hQ4d : Rplus τ Y ^ 2 ≤ Real.exp (gammaB B * Real.log Y) := by
    have : Real.log Y ^ (2 / τ) = Rplus τ Y ^ 2 := by
      unfold Rplus
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
    rw [this, one_mul] at h4d; exact h4d
  have hRl : Rminus B τ Y * Real.log Y = Real.log Y ^ (B + τ) := by
    unfold Rminus
    rw [← Real.rpow_add_one hl0.ne']; congr 1; ring
  have hQ5 : (Cπ + 1) * Real.log Y ^ B ≤ gammaB B / 4 * (Rminus B τ Y * Real.log Y) := by
    rw [hRl]
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ gammaB B / 4 by positivity)
    have e : gammaB B / 4 * ((Cπ + 1) * (4 / gammaB B) * Real.log Y ^ B) =
        (Cπ + 1) * Real.log Y ^ B := by field_simp
    linarith
  have hQ6b : 56 * Real.log Y ≤ ε * Rminus B τ Y := by
    rw [Real.rpow_one] at h6b
    have := mul_le_mul_of_nonneg_left h6b hε₀.le
    have e : ε * (56 / ε * Real.log Y) = 56 * Real.log Y := by field_simp
    have hRm : Rminus B τ Y = Real.log Y ^ (B - 1 + τ) := rfl
    rw [hRm]
    linarith
  have hQ6c : (Cπ + 1) * Real.log Y ^ B ≤ ε / 8 * (Rminus B τ Y * Real.log Y) := by
    rw [hRl]
    have := mul_le_mul_of_nonneg_left h6c (show 0 ≤ ε / 8 by positivity)
    have e : ε / 8 * ((Cπ + 1) * (8 / ε) * Real.log Y ^ B) = (Cπ + 1) * Real.log Y ^ B := by
      field_simp
    linarith
  have hQ8 : (2407 + 1 / (2 * τ)) * Real.log Y ^ 2 ≤ Real.log Y ^ B := by
    rw [Real.rpow_two] at h8; exact h8
  have hQ4b : 4 / 3 * Rplus τ Y ≤ Real.exp (gammaB B * Real.log Y) := h4b
  have hQ6a : 4 / 3 * Rplus τ Y ≤ Real.exp (ε / 4 * Real.log Y) := h6a
  have h123 := p244c_adm_123 B τ ε C₁ X₀ Cπ Y hB hτ hC₁ hCπ hX hl55 hγ4 hN1 hκ hD h1 h2 h3 hQ3b hQ8
  have h456 := p244c_adm_456 B τ ε Cπ Y hB hτ hε₀ hl55 hγ4 hYpos hN1 hN2 hκ hD h2 hQ4a hQ4b hQ4c hQ4d
    hQ5 hQ6a hQ6b hQ6c hQ8
  exact ⟨h123.1, h123.2.1, h123.2.2, h456.1, h456.2.1, h456.2.2⟩
