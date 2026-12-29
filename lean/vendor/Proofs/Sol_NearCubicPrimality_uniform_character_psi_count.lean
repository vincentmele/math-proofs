/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `NearCubicPrimality.uniform_character_psi_count`, Prove2Me theorem 32cd1166-e673-5ebd-8d39-cf847ad6113c
  https://prove2.me/theorems/32cd1166-e673-5ebd-8d39-cf847ad6113c
Submission 4667c851-bc0b-4c4a-b986-16369f6885be by Chengu Wang,
  submitted 2026-12-20 07:47 UTC, accepted 2026-12-20 07:48 UTC.
Statement by Chengu Wang, published 2026-12-20 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-20 07:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_NearCubicPrimality_uniform_character_psi_count`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Theorems.Thm_NearCubicPrimality_uniform_character_ramp_count
import Theorems.Thm_LandauCriterion_psi_error_of_riemannHypothesis
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open NearCubicPrimality Complex ArithmeticFunction
open scoped BigOperators
set_option maxHeartbeats 1200000

/- The elementary RH and noncoprime-prime-power bounds and weight inequality below
are adapted from Prove2Me submission d3a1db47-6183-45ac-a447-c305f7dff68a. -/
namespace NearCubicPsi
private abbrev GRHStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (1 / 2 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0

/-! ### The Riemann hypothesis is the case `q = 1` -/

private theorem zeta_ne_zero (hGRH : GRHStatement) {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) (hw1 : w ≠ 1) :
    riemannZeta w ≠ 0 := by
  have h := hGRH 1 (1 : DirichletCharacter ℂ 1) w hw (fun h => hw1 h.2)
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

private theorem rh_of_grh (hGRH : GRHStatement) : RiemannHypothesis := by
  intro s hs0 htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · by_cases hnat : ∃ n : ℕ, s = -(n : ℂ)
    · obtain ⟨n, rfl⟩ := hnat
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [riemannZeta_zero] at hs0
        · apply htriv
          refine ⟨k - 1, ?_⟩
          have e : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
            rw [Nat.cast_sub hk]; simp
          rw [e]; push_cast; ring
      · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hw : ∀ m : ℕ, ((2 * k + 2 : ℕ) : ℂ) ≠ -(m : ℂ) := by
          intro m hm
          have h1 := congrArg Complex.re hm
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_re, mul_re, re_ofNat,
            natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero, neg_re] at h1
          have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        have hw1 : ((2 * k + 2 : ℕ) : ℂ) ≠ 1 := by
          intro hm
          have h1 := congrArg Complex.re hm
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_re, mul_re, re_ofNat,
            natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero, one_re] at h1
          linarith
        have hfe := riemannZeta_one_sub hw hw1
        have e : (1 : ℂ) - ((2 * k + 2 : ℕ) : ℂ) = -((2 * k + 1 : ℕ) : ℂ) := by
          push_cast; ring
        rw [e, hs0] at hfe
        have h1 : (2 * (Real.pi : ℂ)) ^ (-((2 * k + 2 : ℕ) : ℂ)) ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff]
          intro h
          have : (2 * (Real.pi : ℂ)) ≠ 0 := by
            simp [Real.pi_ne_zero]
          exact this h.1
        have h2 : Complex.Gamma ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero hw
        have h3 : Complex.cos ((Real.pi : ℂ) * ((2 * k + 2 : ℕ) : ℂ) / 2) ≠ 0 := by
          have e3 : (Real.pi : ℂ) * ((2 * k + 2 : ℕ) : ℂ) / 2 = ((k + 1 : ℕ) : ℂ) * Real.pi := by
            push_cast; ring
          have e4 : ((k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) = (((k + 1 : ℕ) : ℝ) * Real.pi : ℝ) := by
            push_cast; ring
          rw [e3, e4, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
          exact_mod_cast pow_ne_zero (k + 1) (by norm_num : (-1 : ℝ) ≠ 0)
        have h4 : riemannZeta ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by
          apply riemannZeta_ne_zero_of_one_lt_re
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_re, mul_re, re_ofNat,
            natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
          linarith
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) h3) h4)
          hfe.symm
    · have hnat' : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn => hnat ⟨n, hn⟩
      have hfe := riemannZeta_one_sub hnat' hs1
      rw [hs0, mul_zero] at hfe
      refine zeta_ne_zero hGRH (w := 1 - s) ?_ ?_ hfe
      · simp only [sub_re, one_re]; linarith
      · intro h1
        have h0 : s = 0 := by linear_combination -h1
        exact hnat' 0 (by simpa using h0)
  · exact zeta_ne_zero hGRH h hs1 hs0

/-! ### Growth of `L'/L` to the right of the critical line -/
private theorem noncoprime_sum_le (q : ℕ) (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q), Λ n ≤
      (Nat.log 2 N : ℝ) * Real.log q := by
  have h0 : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q), Λ n =
      ∑ n ∈ ((Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0),
        Λ n := (Finset.sum_filter_ne_zero _).symm
  rw [h0]
  have hsub : ((Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0) ⊆
      (q ^ Nat.log 2 N).divisors := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨⟨_, hnN⟩, hnc⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hΛ
    have hpq : p ∣ q := by
      by_contra h
      exact hnc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))
    have hk2 : k ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hnN)
    rw [Nat.mem_divisors]
    exact ⟨(pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hk2), pow_ne_zero _ hq⟩
  calc ∑ n ∈ ((Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0), Λ n
      ≤ ∑ n ∈ (q ^ Nat.log 2 N).divisors, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log ((q ^ Nat.log 2 N : ℕ) : ℝ) := vonMangoldt_sum
    _ = (Nat.log 2 N : ℝ) * Real.log q := by
        rw [Nat.cast_pow, Real.log_pow]

private theorem weight_boundsL {y lam : ℝ} (hy : 0 < y) (hlam : 1 < lam) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ max (lam * y / (n : ℝ) - 1) 0 - lam * max (y / (n : ℝ) - 1) 0 ∧
    max (lam * y / (n : ℝ) - 1) 0 - lam * max (y / (n : ℝ) - 1) 0 ≤ lam - 1 ∧
    ((n : ℝ) ≤ y →
      max (lam * y / (n : ℝ) - 1) 0 - lam * max (y / (n : ℝ) - 1) 0 = lam - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam0 : 0 < lam := by linarith
  have e : lam * y / (n : ℝ) = lam * (y / (n : ℝ)) := mul_div_assoc _ _ _
  rw [e]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = y / (n : ℝ) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hiff : (n : ℝ) ≤ y → 1 ≤ r := by
    intro h; rw [hr, le_div_iff₀ hn0, one_mul]; exact h
  rcases le_total 1 r with h | h
  · have h1 : (0 : ℝ) ≤ lam * r - 1 := by nlinarith
    rw [max_eq_left h1, max_eq_left (by linarith : (0 : ℝ) ≤ r - 1)]
    refine ⟨by nlinarith, by nlinarith, fun _ => by ring⟩
  · rw [max_eq_right (by linarith : r - 1 ≤ 0), mul_zero, sub_zero]
    refine ⟨le_max_right _ _, max_le (by nlinarith) (by linarith), fun h' => ?_⟩
    have h1 : r = 1 := le_antisymm h (hiff h')
    rw [h1, mul_one, max_eq_left (by linarith)]

end NearCubicPsi

open NearCubicPsi

private theorem ramp_to_sharp (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x η : ℝ)
    (hx : 2 ≤ x) (hη : 0 < η) (hwidth : η*x ≤ 1) :
    let lam := 1+η
    let ramp (z : ℝ) : ℂ := ∑ n ∈ Finset.range (⌊z⌋₊+1),
      ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod M)*((max (z/(n:ℝ)-1) 0:ℝ):ℂ)
    let sharp : ℂ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod M)
    ‖((η:ℂ)*sharp)-(ramp (lam*x)-(lam:ℂ)*ramp x)‖ ≤ η*Real.log (x+1) := by
  classical
  intro lam ramp sharp
  have hxp : 0 < x := by linarith
  have hl : 1 < lam := by dsimp[lam]; linarith
  have hlx : x ≤ lam*x := by dsimp[lam]; nlinarith
  have hwidth' : lam*x ≤ x+1 := by dsimp[lam]; linarith
  have hfloor : ⌊x⌋₊ ≤ ⌊lam*x⌋₊ := Nat.floor_le_floor hlx
  have hfloor' : ⌊lam*x⌋₊ ≤ ⌊x⌋₊+1 := by
    rw [← Nat.floor_add_one hxp.le]
    exact Nat.floor_le_floor hwidth'
  let a (n : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod M)
  let w (n : ℕ) : ℝ := max (lam*x/(n:ℝ)-1) 0 - lam*max (x/(n:ℝ)-1) 0
  have hpad : ramp x = ∑ n ∈ Finset.range (⌊lam*x⌋₊+1), a n*((max (x/(n:ℝ)-1) 0:ℝ):ℂ) := by
    dsimp[ramp,a]
    apply Finset.sum_subset (by intro n hn; exact Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le (Nat.succ_le_succ hfloor)))
    intro n hnm hn
    have hn' : ⌊x⌋₊ < n := by simp only [Finset.mem_range] at hn; omega
    have hnreal : x < (n:ℝ) := (Nat.floor_lt hxp.le).mp hn'
    have hnp : (0:ℝ) < n := by linarith
    have hh : x/(n:ℝ) ≤ 1 := (div_le_iff₀ hnp).mpr (by linarith)
    simp [max_eq_right (by linarith : x/(n:ℝ)-1≤0)]
  have hdiff : ramp (lam*x)-(lam:ℂ)*ramp x = ∑ n ∈ Finset.range (⌊lam*x⌋₊+1), a n*(w n:ℂ) := by
    rw [hpad]
    change (∑ n ∈ Finset.range (⌊lam*x⌋₊+1), a n*((max (lam*x/(n:ℝ)-1) 0:ℝ):ℂ)) - _ = _
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp[w]
    push_cast
    ring
  have hsharp : ∑ n ∈ Finset.range (⌊x⌋₊+1), a n*(w n:ℂ) = (η:ℂ)*sharp := by
    unfold sharp
    rw [← Nat.range_succ_eq_Icc_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hzero : n=0
    · simp [hzero,a]
    · have hn1 : 1 ≤ n := by omega
      have hnle : (n:ℝ) ≤ x := (Nat.le_floor_iff hxp.le).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
      have hh := (weight_boundsL hxp hl hn1).2.2 hnle
      change w n=lam-1 at hh
      have he : lam-1=η := by dsimp[lam]; ring
      rw [hh,he,mul_comm]
  rw [hdiff]
  rcases (show ⌊lam*x⌋₊=⌊x⌋₊ ∨ ⌊lam*x⌋₊=⌊x⌋₊+1 by omega) with h | h
  · rw [h,hsharp,sub_self,norm_zero]
    exact mul_nonneg hη.le (Real.log_nonneg (by linarith))
  · rw [h,Finset.sum_range_succ,hsharp]
    rw [show (η:ℂ)*sharp-((η:ℂ)*sharp+a (⌊x⌋₊+1)*(w (⌊x⌋₊+1):ℂ)) = -(a (⌊x⌋₊+1)*(w (⌊x⌋₊+1):ℂ)) by ring,norm_neg,norm_mul]
    let n := ⌊x⌋₊+1
    have hn : 1 ≤ n := by dsimp[n]; omega
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnsize : (n:ℝ) ≤ x+1 := by dsimp[n]; push_cast; linarith [Nat.floor_le hxp.le]
    have hwt := weight_boundsL hxp hl hn
    have hw0 : 0 ≤ w n := hwt.1
    have hwη : w n ≤ η := by dsimp [w]; have h := hwt.2.1; dsimp [lam] at h; dsimp [lam]; linarith
    change ‖a n‖ * ‖(w n:ℂ)‖ ≤ _
    have ha : ‖a n‖ ≤ Real.log (x+1) := by
      change ‖((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod M)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n*1 := mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ _ := by rw[mul_one]; exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnp hnsize)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
    calc
      _ ≤ Real.log (x+1)*η := mul_le_mul ha hwη hw0 (Real.log_nonneg (by linarith))
      _ = _ := by ring

private theorem principal_difference (M : ℕ) [NeZero M] (x : ℝ) (hx : 2 ≤ x) :
    ‖(∑ r ∈ Finset.Icc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt r:ℝ):ℂ)*(1:DirichletCharacter ℂ M) (r:ZMod M)) -
      (Chebyshev.psi x : ℂ)‖ ≤ 2*Real.log x*Real.log (M:ℝ) := by
  classical
  rw [Chebyshev.psi_eq_sum_Icc,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  have h : (∑ r ∈ Finset.Icc 0 ⌊x⌋₊, (((ArithmeticFunction.vonMangoldt r:ℝ):ℂ)*(1:DirichletCharacter ℂ M) (r:ZMod M) -
      ((ArithmeticFunction.vonMangoldt r:ℝ):ℂ))) =
      -((∑ r ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime M),ArithmeticFunction.vonMangoldt r:ℝ):ℂ) := by
    rw [Finset.sum_filter,Complex.ofReal_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : r.Coprime M
    · rw [if_neg (not_not.mpr h),Complex.ofReal_zero,neg_zero,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one,sub_self]
    · rw [if_pos h,MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu)),mul_zero,zero_sub]
  rw [h,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  have hnc := noncoprime_sum_le M (NeZero.ne M) ⌊x⌋₊
  have heq : (Finset.Icc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime M) =
      (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime M) ∪ (({0}:Finset ℕ).filter (fun n => ¬ n.Coprime M)) := by
    ext r; simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union,Finset.mem_singleton]; omega
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime M)) (({0}:Finset ℕ).filter (fun n => ¬ n.Coprime M)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    have hlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have hz := Finset.mem_singleton.mp (Finset.mem_filter.mp hn').1
    omega
  have hz : ∑ n ∈ (({0}:Finset ℕ).filter (fun n => ¬ n.Coprime M)), ArithmeticFunction.vonMangoldt n = 0 := by
    rw [Finset.sum_filter]
    simp
  rw [heq,Finset.sum_union hdisj,hz,add_zero]
  have hN : 0 < ⌊x⌋₊ := by exact Nat.floor_pos.mpr (by linarith)
  have hpow : (2:ℝ)^Nat.log 2 ⌊x⌋₊ ≤ x := (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne' : (2:ℝ)^Nat.log 2 ⌊x⌋₊ ≤ (⌊x⌋₊:ℝ)).trans (Nat.floor_le (by linarith))
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 ⌊x⌋₊) hpow
  rw [Real.log_pow] at hh
  have hlog2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (Nat.log 2 ⌊x⌋₊:ℝ) ≤ 2*Real.log x := by nlinarith [mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (Nat.log 2 ⌊x⌋₊:ℝ) by positivity)]
  exact hnc.trans (mul_le_mul_of_nonneg_right hlog (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))))

theorem _root_.P2MRelease.sol_NearCubicPrimality_uniform_character_psi_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 2 ≤ x →
      ‖(∑ r ∈ Finset.Icc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt r:ℝ):ℂ) * χ (r:ZMod M)) -
        (if χ = 1 then (x:ℂ) else 0)‖ ≤ C * Real.sqrt x * Real.log x * Real.log ((M:ℝ)*x) := by
  classical
  obtain ⟨C,hC,hramp⟩ := uniform_character_ramp_count hGRH
  obtain ⟨B,hB⟩ := LandauCriterion.psi_error_of_riemannHypothesis (rh_of_grh hGRH)
  refine ⟨2000*C+|B|+6,by positivity,?_⟩
  intro M inst χ x hx
  have hxp : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx2 : 1/2 ≤ Real.log x := hlog2.trans (Real.log_le_log (by norm_num) hx)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hMp : (0:ℝ) < M := by linarith
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg hM1
  have hlogMx : Real.log ((M:ℝ)*x) = Real.log M+Real.log x := Real.log_mul hMp.ne' hxp.ne'
  have hlogMx2 : 1/2 ≤ Real.log ((M:ℝ)*x) := by rw [hlogMx]; linarith
  have hlogMxpos : 0 < Real.log ((M:ℝ)*x) := by linarith
  have hsqrt : 1 ≤ Real.sqrt x := by exact (Real.le_sqrt (by norm_num) hxp.le).mpr (by linarith)
  let S : ℂ := ∑ r ∈ Finset.Icc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt r:ℝ):ℂ)*χ (r:ZMod M)
  by_cases hχ : χ=1
  · subst χ
    simp only [if_pos rfl]
    have h1 := principal_difference M x hx
    have h2 := hB x hx
    have h2' : ‖((Chebyshev.psi x:ℝ):ℂ)-(x:ℂ)‖ ≤ |B| * Real.sqrt x*(Real.log x)^2 := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact h2.trans (by gcongr; exact le_abs_self B)
    have h3 := norm_add_le (S-(Chebyshev.psi x:ℂ)) ((Chebyshev.psi x:ℂ)-(x:ℂ))
    rw [show S-(Chebyshev.psi x:ℂ)+((Chebyshev.psi x:ℂ)-(x:ℂ))=S-(x:ℂ) by ring] at h3
    change ‖S-(x:ℂ)‖ ≤ _
    have h1' : 2*Real.log x*Real.log (M:ℝ) ≤ 2*Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by
      have hML : Real.log (M:ℝ) ≤ Real.log ((M:ℝ)*x) := by rw [hlogMx]; linarith
      calc
        _ ≤ 2*Real.log x*Real.log ((M:ℝ)*x) := by gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2*Real.log x*Real.log ((M:ℝ)*x) by positivity)]
    have h2'' : |B| * Real.sqrt x*(Real.log x)^2 ≤ |B| * Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by
      have hlogle : Real.log x ≤ Real.log ((M:ℝ)*x) := by rw [hlogMx]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hlogle (show 0 ≤ |B| * Real.sqrt x*Real.log x by positivity)]
    have h0 : 0 ≤ Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by positivity
    linarith [mul_nonneg (show 0 ≤ 2000*C+4 by positivity) h0]
  · simp only [if_neg hχ,sub_zero]
    let J := Nat.clog 2 (⌊x⌋₊+1)
    let η : ℝ := ((2:ℝ)^J)⁻¹
    let lam := 1+η
    have hη : 0 < η := by dsimp[η]; positivity
    have hJpow : x < (2:ℝ)^J := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (⌊x⌋₊+1))
    have hwidth : η*x ≤ 1 := by dsimp[η]; rw [← div_eq_inv_mul]; exact (div_le_one (by positivity)).mpr hJpow.le
    have h2floor : 2 ≤ ⌊x⌋₊ := Nat.le_floor (show (2:ℝ)≤x from hx)
    have hJp : 0 < J := Nat.clog_pos (by decide) (by omega)
    have hJprev : (2:ℝ)^(J-1) < (⌊x⌋₊:ℝ)+1 := by
      exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) (by omega : 1 < ⌊x⌋₊+1))
    have hJlog := Real.log_lt_log (by positivity : 0 < (2:ℝ)^(J-1)) hJprev
    rw [Real.log_pow,Nat.cast_sub (by omega : 1 ≤ J),Nat.cast_one] at hJlog
    have hlogxp : Real.log ((⌊x⌋₊:ℝ)+1) ≤ 2*Real.log x := by
      have h := Real.log_le_log (by positivity : 0 < (⌊x⌋₊:ℝ)+1) (show (⌊x⌋₊:ℝ)+1 ≤ 2*x by linarith [Nat.floor_le hxp.le])
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hxp.ne'] at h
      linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hx]
    have hJ : (J:ℝ)+1 ≤ 10*Real.log x := by
      have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
      have h := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (J:ℝ)-1 by linarith)
      linarith
    have hlog56 : Real.log (56*(M:ℝ)) + ((J:ℝ)+1) ≤ 128*Real.log ((M:ℝ)*x) := by
      rw [Real.log_mul (by norm_num) hMp.ne', hlogMx]
      have h := Real.log_le_self (show 0 ≤ (56:ℝ) by norm_num)
      linarith
    let ramp (z : ℝ) : ℂ := ∑ n ∈ Finset.range (⌊z⌋₊+1),
      ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod M)*((max (z/(n:ℝ)-1) 0:ℝ):ℂ)
    let R : ℂ := ramp (lam*x)-(lam:ℂ)*ramp x
    have hR : ‖R‖ ≤ C*η*Real.sqrt x*((J:ℝ)+1)*(Real.log (56*(M:ℝ))+((J:ℝ)+1)) := hramp M χ hχ J x (by linarith)
    have hdiff : ‖(η:ℂ)*S-R‖ ≤ η*Real.log (x+1) := ramp_to_sharp M χ x η hx hη hwidth
    have htri := norm_add_le ((η:ℂ)*S-R) R
    rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη] at htri
    have hS : ‖S‖ ≤ Real.log (x+1)+C*Real.sqrt x*((J:ℝ)+1)*(Real.log (56*(M:ℝ))+((J:ℝ)+1)) := by
      apply le_of_mul_le_mul_left ?_ hη
      linarith
    have hlogxp' : Real.log (x+1) ≤ 2*Real.log x := by
      have h := Real.log_le_log (by linarith : 0 < x+1) (by linarith : x+1≤2*x)
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hxp.ne'] at h
      linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hx]
    have hterm : C*Real.sqrt x*((J:ℝ)+1)*(Real.log (56*(M:ℝ))+((J:ℝ)+1)) ≤
        1280*C*Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by
      calc
        _ ≤ C*Real.sqrt x*(10*Real.log x)*(128*Real.log ((M:ℝ)*x)) := by
          gcongr
          exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
        _ = _ := by ring
    have hrem : Real.log (x+1) ≤ 4*Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by
      have h : (1:ℝ) ≤ 2*Real.sqrt x*Real.log ((M:ℝ)*x) := by nlinarith [mul_le_mul hsqrt hlogMx2 (by norm_num : 0≤(1:ℝ)/2) (Real.sqrt_nonneg x)]
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.log x by positivity)]
    change ‖S‖ ≤ _
    have h0 : 0 ≤ Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by positivity
    linarith [mul_nonneg (show 0 ≤ 720*C+|B|+2 by positivity) h0]
