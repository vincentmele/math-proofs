/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.grh_prime_sum`, Prove2Me theorem 1a54d1ee-c1f9-53ea-9031-a65697c5626f
  https://prove2.me/theorems/1a54d1ee-c1f9-53ea-9031-a65697c5626f
Submission a05bb3ee-d3ce-48cc-b9b1-84ebedb174df by vincentmele,
  submitted 2026-12-23 01:38 UTC, accepted 2026-12-23 01:44 UTC.
Statement by vincentmele, published 2026-12-22 20:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 01:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_grh_prime_sum`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_NearCubicPrimality_uniform_character_theta_count
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_abel_core (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (B Y K : ℝ) (hB : 1 ≤ B) (hY : 0 < Y)
    (huB : ∀ t, B ≤ t → u t = 0) (hK : ∀ t, |deriv u t| ≤ K)
    (c : ℕ → ℂ) (κ : ℂ) (Ebd : ℝ)
    (hE : ∀ t ∈ Set.Icc (0:ℝ) (B * Y), ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ)‖ ≤ Ebd) :
    ‖(∑ k ∈ Finset.Icc 0 ⌊B * Y⌋₊, ((u ((k:ℝ) / Y) : ℝ) : ℂ) * c k) -
        κ * ((Y * ∫ v in Set.Ioi (0:ℝ), u v : ℝ) : ℂ)‖ ≤ K * B * Ebd := by
  have hB0 : 0 < B := by linarith
  have hb : 0 ≤ B * Y := by positivity
  have hfd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((u (t / Y) : ℝ) : ℂ))
      (((deriv u (t / Y) / Y : ℝ)) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t / Y) (1 / Y) t := (hasDerivAt_id t).div_const Y
    have h2 : HasDerivAt u (deriv u (t / Y)) (t / Y) :=
      ((hu.differentiable (by simp)) _).hasDerivAt
    have h3 := (h2.comp t h1).ofReal_comp
    exact h3.congr_deriv (by push_cast; ring)
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ => ((u (t / Y) : ℝ) : ℂ)) t
      = ((deriv u (t / Y) / Y : ℝ) : ℂ) := fun t => (hfd t).deriv
  have hdc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hfc : Continuous (deriv (fun t : ℝ => ((u (t / Y) : ℝ) : ℂ))) := by
    have : deriv (fun t : ℝ => ((u (t / Y) : ℝ) : ℂ)) = fun t => (((deriv u (t/Y) / Y : ℝ)) : ℂ) :=
      funext hderiv
    rw [this]
    exact Complex.continuous_ofReal.comp ((hdc.comp (continuous_id.div_const Y)).div_const Y)
  set f : ℝ → ℂ := fun t : ℝ => ((u (t / Y) : ℝ) : ℂ) with hf
  have hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 0 (B * Y)) := hfc.integrableOn_Icc
  have hA := sum_mul_eq_sub_integral_mul c hb (fun t _ => (hfd t).differentiableAt) hint
  have hfb : f (B * Y) = 0 := by
    simp only [hf]
    rw [mul_div_cancel_right₀ _ hY.ne', huB B le_rfl]; simp
  -- integrability
  have hI1 : MeasureTheory.IntegrableOn
      (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc 0 (B * Y)) :=
    (integrableOn_mul_sum_Icc c le_rfl hint).mono_set Set.Ioc_subset_Icc_self
  have hI2 : MeasureTheory.IntegrableOn (fun t : ℝ => deriv f t * (t : ℂ)) (Set.Ioc 0 (B * Y)) :=
    (hfc.mul Complex.continuous_ofReal).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  -- integration by parts
  have hIBP : ∫ t in (0:ℝ)..(B * Y), (t : ℂ) * deriv f t =
      ((B * Y : ℝ) : ℂ) * f (B * Y) - ((0:ℝ) : ℂ) * f 0 - ∫ t in (0:ℝ)..(B * Y), (1 : ℂ) * f t := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (t : ℂ)) (v := f) (u' := fun _ => (1 : ℂ)) (v' := deriv f)
    · intro x _; exact (hasDerivAt_id x).ofReal_comp
    · intro x _; exact hfd x |>.differentiableAt.hasDerivAt
    · exact intervalIntegrable_const
    · exact hfc.intervalIntegrable _ _
  have hJ : ∫ t in Set.Ioc 0 (B * Y), deriv f t * (t : ℂ) =
      - ((Y * ∫ v in Set.Ioi (0:ℝ), u v : ℝ) : ℂ) := by
    have h1 : ∫ t in Set.Ioc 0 (B * Y), deriv f t * (t : ℂ) =
        ∫ t in (0:ℝ)..(B * Y), (t : ℂ) * deriv f t := by
      rw [intervalIntegral.integral_of_le hb]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t _ => mul_comm _ _)
    rw [h1, hIBP, hfb]
    have h2 : ∫ t in (0:ℝ)..(B * Y), (1 : ℂ) * f t =
        ((Y * ∫ v in (0:ℝ)..B, u v : ℝ) : ℂ) := by
      simp only [one_mul, hf]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_div (fun x => u x) hY.ne']
      rw [mul_div_cancel_right₀ _ hY.ne']
      simp
    have h3 : ∫ v in Set.Ioi (0:ℝ), u v = ∫ v in (0:ℝ)..B, u v := by
      rw [intervalIntegral.integral_of_le hB0.le]
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Set.Ioc_subset_Ioi_self
      intro x hx
      exact huB x (by by_contra h; exact hx.2 ⟨hx.1, (not_le.mp h).le⟩)
    rw [h2, h3]; simp
  have hsplit : ∫ t in Set.Ioc 0 (B * Y), deriv f t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ))
      = (∫ t in Set.Ioc 0 (B * Y), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        κ * ∫ t in Set.Ioc 0 (B * Y), deriv f t * (t : ℂ) := by
    have : (fun t : ℝ => deriv f t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ))) =
        fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - κ * (deriv f t * (t : ℂ)) := by
      funext t; ring
    rw [this, MeasureTheory.integral_sub hI1 (hI2.const_mul κ), MeasureTheory.integral_const_mul]
  have hbound : ‖∫ t in Set.Ioc 0 (B * Y),
      deriv f t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ))‖ ≤ (K / Y * Ebd) * (B * Y) := by
    have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
      (s := Set.Ioc 0 (B * Y)) (C := K / Y * Ebd)
      (f := fun t : ℝ => deriv f t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ)))
      (by simp) ?_
    · simpa [MeasureTheory.Measure.real, hb] using this
    · intro t ht
      have hE' := hE t ⟨ht.1.le, ht.2⟩
      rw [norm_mul, hderiv]
      have hd : ‖((deriv u (t / Y) / Y : ℝ) : ℂ)‖ ≤ K / Y := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hY]
        exact div_le_div_of_nonneg_right (hK _) hY.le
      exact mul_le_mul hd hE' (norm_nonneg _) (by
        have := (norm_nonneg _).trans hE'
        have h0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
        positivity)
  have key : (∑ k ∈ Finset.Icc 0 ⌊B * Y⌋₊, ((u ((k:ℝ) / Y) : ℝ) : ℂ) * c k) -
        κ * ((Y * ∫ v in Set.Ioi (0:ℝ), u v : ℝ) : ℂ) =
      -(∫ t in Set.Ioc 0 (B * Y), deriv f t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ))) := by
    rw [hsplit, hJ]
    have hA' : (∑ k ∈ Finset.Icc 0 ⌊B * Y⌋₊, ((u ((k:ℝ) / Y) : ℝ) : ℂ) * c k) =
        - ∫ t in Set.Ioc 0 (B * Y), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
      rw [show (∑ k ∈ Finset.Icc 0 ⌊B * Y⌋₊, ((u ((k:ℝ) / Y) : ℝ) : ℂ) * c k) =
        ∑ k ∈ Finset.Icc 0 ⌊B * Y⌋₊, f k * c k from rfl, hA, hfb]
      simp
    rw [hA']; ring
  rw [key, norm_neg]
  refine hbound.trans (le_of_eq ?_)
  field_simp


private theorem p186_final_ineq (K B C q Y : ℝ) (hK : 0 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) (hq : 1 ≤ q)
    (hY : Real.exp 4 ≤ Y) :
    K * B * (2 + C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y))) ≤
      (K * B * (2 + C * Real.sqrt B * (1 + Real.log B) * (2 + Real.log B))) * Real.sqrt Y *
        (Real.log Y) ^ 2 * Real.log (3 * q) := by
  have hB0 : 0 < B := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hL : 4 ≤ Real.log Y := (Real.le_log_iff_exp_le hY0).2 hY
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hq0 : 0 < q := by linarith
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hlq : 1 ≤ Real.log (3 * q) := by
    refine hl3.trans (Real.log_le_log (by norm_num) ?_)
    linarith
  have hlq1 : Real.log q ≤ Real.log (3 * q) := Real.log_le_log hq0 (by linarith)
  have hs : 1 ≤ Real.sqrt Y := by
    rw [Real.one_le_sqrt]; linarith [Real.add_one_le_exp 4]
  have hsB : Real.sqrt (B * Y) = Real.sqrt B * Real.sqrt Y := Real.sqrt_mul hB0.le Y
  have hlogBY : Real.log (B * Y) = Real.log B + Real.log Y := Real.log_mul hB0.ne' hY0.ne'
  have hlogqBY : Real.log (q * (B * Y)) = Real.log q + Real.log B + Real.log Y := by
    rw [Real.log_mul hq0.ne' (by positivity), hlogBY]; ring
  have hq1 : 0 ≤ Real.log q := Real.log_nonneg hq
  set L := Real.log Y with hLdef
  set lB := Real.log B with hlBdef
  set lq := Real.log (3 * q) with hlqdef
  have A1 : Real.log (B * Y) ≤ (1 + lB) * L := by rw [hlogBY]; nlinarith
  have A2 : Real.log (q * (B * Y)) ≤ (2 + lB) * L * lq := by
    rw [hlogqBY]; nlinarith
  have A1' : 0 ≤ Real.log (B * Y) := by rw [hlogBY]; linarith
  have A2' : 0 ≤ Real.log (q * (B * Y)) := by rw [hlogqBY]; linarith
  have hsq : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have hsY : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hX : 0 ≤ C * Real.sqrt (B * Y) := by positivity
  set P := C * Real.sqrt B * (1 + lB) * (2 + lB) with hP
  have hP0 : 0 ≤ P := by positivity
  set Z := Real.sqrt Y * L ^ 2 * lq with hZ
  have hZ1 : 1 ≤ Z := by
    have : 1 ≤ L ^ 2 := by nlinarith
    have h1 : 1 ≤ Real.sqrt Y * L ^ 2 := by nlinarith
    nlinarith
  have hT : C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)) ≤ P * Z := by
    have h1 : C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)) ≤
        C * Real.sqrt (B * Y) * ((1 + lB) * L) * ((2 + lB) * L * lq) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left A1 hX) A2 A2' (by positivity)
    calc _ ≤ _ := h1
      _ = P * Z := by rw [hsB, hP, hZ]; ring
  have h2 : 2 + C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)) ≤ (2 + P) * Z := by
    nlinarith
  have hKB : 0 ≤ K * B := by positivity
  calc K * B * (2 + C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)))
      ≤ K * B * ((2 + P) * Z) := mul_le_mul_of_nonneg_left h2 hKB
    _ = _ := by rw [hP, hZ]; ring

private theorem p186_grh_prime_sum_main (hGRH : GRHStatement) (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q)) -
          (if χ = 1 then (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q) := by
  obtain ⟨C, hC, hθ⟩ := NearCubicPrimality.uniform_character_theta_count
    (fun q _ χ s h1 h2 => hGRH q χ s h1 h2)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  obtain ⟨b, hb⟩ := hsupp.bddAbove
  set B : ℝ := max b 0 + 1 with hBdef
  have hB : 1 ≤ B := by have := le_max_right b 0; linarith
  have huB : ∀ t, B ≤ t → u t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hb hmem
    have := le_max_left b 0
    linarith
  have hdc : Continuous (deriv u) := hu1.continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := hdc.bounded_above_of_compact_support hsupp.deriv
  have hK' : ∀ t, |deriv u t| ≤ K := fun t => by simpa using hK t
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' 0)
  refine ⟨K * B * (2 + C * Real.sqrt B * (1 + Real.log B) * (2 + Real.log B)), ?_⟩
  intro q _ χ Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp 4]
  have hBY1 : 1 ≤ B * Y := by nlinarith
  set c : ℕ → ℂ := fun k => if Nat.Prime k then ((Real.log k : ℝ) : ℂ) * χ (k : ZMod q) else 0
    with hc
  set κ : ℂ := if χ = 1 then 1 else 0 with hκdef
  have hκ1 : ‖κ‖ ≤ 1 := by
    simp only [hκdef]; split_ifs <;> simp
  set Ebd : ℝ := 2 + C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)) with hEbd
  have hlogBY : 0 ≤ Real.log (B * Y) := Real.log_nonneg hBY1
  have hlogqBY : 0 ≤ Real.log (q * (B * Y)) := Real.log_nonneg (by nlinarith)
  have hE : ∀ t ∈ Set.Icc (0:ℝ) (B * Y), ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - κ * (t : ℂ)‖ ≤ Ebd := by
    intro t ht
    by_cases h2 : 2 ≤ t
    · have h := hθ q χ t h2
      have hk : (if χ = 1 then (t : ℂ) else 0) = κ * (t : ℂ) := by
        by_cases hχ : χ = 1 <;> simp [hκdef, hχ]
      rw [hk] at h
      have ht0 : 0 < t := by linarith
      have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have h3 : C * Real.sqrt t * Real.log t * Real.log ((q : ℝ) * t) ≤
          C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)) := by
        have s1 : Real.sqrt t ≤ Real.sqrt (B * Y) := Real.sqrt_le_sqrt ht.2
        have s2 : Real.log t ≤ Real.log (B * Y) := Real.log_le_log ht0 ht.2
        have s3 : Real.log ((q : ℝ) * t) ≤ Real.log (q * (B * Y)) :=
          Real.log_le_log (by positivity) (by gcongr; exact ht.2)
        have s3' : 0 ≤ Real.log ((q : ℝ) * t) := Real.log_nonneg (by nlinarith)
        have := hC.le
        gcongr
      have h4 : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = ∑ r ∈ Finset.Icc 0 ⌊t⌋₊,
          if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod q) else 0 := rfl
      rw [h4]
      linarith
    · push_neg at h2
      have hfl : ⌊t⌋₊ < 2 := (Nat.floor_lt ht.1).2 (by exact_mod_cast h2)
      have hS : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have : k ≤ 1 := by have := (Finset.mem_Icc.1 hk).2; omega
        interval_cases k <;> simp [hc]
      rw [hS, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have : 0 ≤ C * Real.sqrt (B * Y) * Real.log (B * Y) * Real.log (q * (B * Y)) := by positivity
      have h5 : ‖κ‖ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hκ1 ht.1
      rw [hEbd]
      nlinarith
  have hcore := p186_abel_core u hu1 B Y K hB hY0 huB hK' c κ Ebd hE
  have hsum : (∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q)) =
      ∑ k ∈ Finset.Icc 0 ⌊B * Y⌋₊, ((u ((k : ℝ) / Y) : ℝ) : ℂ) * c k := by
    set G : ℕ → ℂ := fun k => ((u ((k : ℝ) / Y) * Real.log k : ℝ) : ℂ) * χ ((k : ℕ) : ZMod q)
      with hG
    have e1 : (∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) *
        χ ((p : ℕ) : ZMod q)) = ∑' k : {k : ℕ | k.Prime}, G k := rfl
    rw [e1, tsum_subtype {k : ℕ | k.Prime} G]
    have hzero : ∀ k ∉ Finset.Icc 0 ⌊B * Y⌋₊, Set.indicator {k : ℕ | k.Prime} G k = 0 := by
      intro k hk
      have hk' : B * Y < k := by
        have : ⌊B * Y⌋₊ < k := by simpa using hk
        exact (Nat.floor_lt (by positivity)).1 this
      have : B ≤ (k : ℝ) / Y := by rw [le_div_iff₀ hY0]; exact hk'.le
      have hu0 := huB _ this
      simp only [Set.indicator, Set.mem_setOf_eq]
      split_ifs
      · simp [hG, hu0]
      · rfl
    rw [tsum_eq_sum hzero]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · simp [Set.indicator, hp, hG, hc]; push_cast; ring
    · simp [Set.indicator, hp, hc]
  have hκ : (if χ = 1 then (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ) else 0) =
      κ * ((Y * ∫ v in Set.Ioi (0:ℝ), u v : ℝ) : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [hκdef, hχ, mul_comm]
  rw [hsum, hκ]
  exact hcore.trans (p186_final_ineq K B C q Y hK0 hB hC hq1 hY)

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_grh_prime_sum (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q)) -
          (if χ = 1 then (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q) :=
  ABCarmichael.p186_grh_prime_sum_main hGRH u hu hsupp hpos
