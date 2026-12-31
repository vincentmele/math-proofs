/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246o_zeta_inv`, Prove2Me theorem f3b0b1ff-4926-5139-b5d4-91e8244eb884
  https://prove2.me/theorems/f3b0b1ff-4926-5139-b5d4-91e8244eb884
Submission cb8df900-8ccf-450e-99de-60e71a8bbcdb by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC.
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_zeta_inv`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_SWPort_Davenport_zeta_zero_free_region
import Theorems.Thm_SWPort_Davenport_logDeriv_LFunction_region_bound

/-!
# A polynomial bound for `1/ζ` in a zero-free region of de la Vallée Poussin type

From the classical zero-free region (`SWPort.Davenport.zeta_zero_free_region`) and the bound
`ζ'/ζ(s) + 1/(s-1) ≪ log²(|t|+2)` there (`SWPort.Davenport.logDeriv_LFunction_region_bound`, for the
character modulo `1`), Grönwall's inequality along horizontal segments gives
`‖ζ(s)⁻¹‖ ≤ K (|t|+2)^{3/2}` in a narrower region. Points on the real axis follow by continuity.
-/

open Complex

namespace P246oZetaInv

/-- `‖ζ(s)⁻¹‖ ≤ σ/(σ - 1)` for `σ = Re s > 1`. -/
private lemma inv_zeta_le {s : ℂ} (hs : 1 < s.re) : ‖(riemannZeta s)⁻¹‖ ≤ s.re / (s.re - 1) := by
  have h1 : (riemannZeta s)⁻¹ = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s := by
    have := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at this
    exact (eq_inv_of_mul_eq_one_right this).symm
  rw [h1]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := Real.summable_one_div_nat_rpow.mpr hs
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖
      ≤ 1 / (n : ℝ) ^ s.re := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · positivity
    · have hn : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
      gcongr
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hnorm : Summable (fun n => ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hσ0 : s.re ≠ 0 := by linarith
  calc ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖
      ≤ ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := hnorm.tsum_le_tsum hle hsum
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
        rw [hsum.tsum_eq_zero_add]
        simp [Real.zero_rpow hσ0]
    _ ≤ s.re / (s.re - 1) := by
        have h2 := ZetaAsymptotics.zeta_limit_aux1 hs
        have h3 : 0 ≤ ZetaAsymptotics.termTSum s.re :=
          tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n + 1) s.re
        have h4 : s.re / (s.re - 1) = 1 + 1 / (s.re - 1) := by
          field_simp [show s.re - 1 ≠ 0 by linarith]
          ring
        rw [h4]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s.re) h3]

/-- The key estimate off the real axis, in the region of width `2c`. -/
private lemma main_bound {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hc16 : c ≤ 1 / 16) (hcC : 12 * c * C ≤ 1)
    (hzf : ∀ s : ℂ, s ≠ 1 → 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0)
    (hLD : ∀ s : ℂ, s ≠ 1 → 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re →
        ‖deriv riemannZeta s / riemannZeta s + 1 / (s - 1)‖ ≤ C * Real.log (|s.im| + 2) ^ 2)
    (s : ℂ) (ht : s.im ≠ 0) (hσ : 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 128 / c ^ 2 * (|s.im| + 2) ^ (3 / 2 : ℝ) := by
  set t := s.im with ht_def
  set σ := s.re with hσ_def
  set y : ℝ := |t| + 2 with hy_def
  set L := Real.log y with hL_def
  have hy2 : 2 ≤ y := by have := abs_nonneg t; linarith
  have hy0 : 0 < y := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hy2
  have hL0 : 0 < L := by linarith
  have hcL : c ≤ L := by linarith
  have hcL1 : c / L ≤ 1 / 8 := by
    rw [div_le_iff₀ hL0]; nlinarith
  have hcL0 : 0 < c / L := div_pos hc hL0
  -- `L² ≤ 64 y^{1/4}` and `L ≤ y`
  have hLy8 : L ≤ 8 * y ^ (1 / 8 : ℝ) := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 8)
    have h8 : y ^ (1 / 8 : ℝ) / (1 / 8) = 8 * y ^ (1 / 8 : ℝ) := by ring
    linarith
  have hLsq : L ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    have h0 : 0 ≤ L := hL0.le
    have : L ^ 2 ≤ (8 * y ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hLy8 2
    have h2 : (8 * y ^ (1 / 8 : ℝ)) ^ 2 = 64 * y ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 8 : ℝ)), ← Real.rpow_mul hy0.le]
      norm_num
    linarith
  have hLy : L ≤ y := by
    have := Real.log_le_sub_one_of_pos hy0; linarith
  have hy14 : 1 ≤ y ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hy32 : y ≤ y ^ (3 / 2 : ℝ) := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set σ₀ := 1 + c / L with hσ₀_def
  by_cases hbig : σ₀ < σ
  · -- right of `σ₀`: the trivial bound
    have h1 : 1 < σ := by linarith
    have := inv_zeta_le (s := s) h1
    have hmono : σ / (σ - 1) ≤ 1 + L / c := by
      have e1 : σ / (σ - 1) = 1 + 1 / (σ - 1) := by
        field_simp [show σ - 1 ≠ 0 by linarith]; ring
      have e2 : 1 / (σ - 1) ≤ L / c := by
        rw [div_le_div_iff₀ (by linarith) hc]
        have : c / L < σ - 1 := by linarith
        rw [div_lt_iff₀ hL0] at this
        linarith
      linarith
    have hfin : 1 + L / c ≤ 128 / c ^ 2 * y ^ (3 / 2 : ℝ) := by
      have hc1 : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
      have e3 : L / c ≤ y / c := div_le_div_of_nonneg_right hLy hc.le
      have e5 : 1 ≤ y / c := by rw [le_div_iff₀ hc]; linarith
      have e6 : y / c ≤ y ^ (3 / 2 : ℝ) / c := div_le_div_of_nonneg_right hy32 hc.le
      have e7 : 2 * (y ^ (3 / 2 : ℝ) / c) ≤ 128 / c ^ 2 * y ^ (3 / 2 : ℝ) := by
        have hY : 0 ≤ y ^ (3 / 2 : ℝ) := by positivity
        have e8 : 128 / c ^ 2 * y ^ (3 / 2 : ℝ) = (y ^ (3 / 2 : ℝ) / c) * (128 / c) := by
          field_simp
        rw [e8]
        have : 2 ≤ 128 / c := by rw [le_div_iff₀ hc]; linarith
        have h0 : 0 ≤ y ^ (3 / 2 : ℝ) / c := by positivity
        nlinarith
      linarith
    linarith
  push_neg at hbig
  -- Grönwall along `u ↦ σ₀ - u + i t`, `0 ≤ u ≤ σ₀ - σ`
  set p : ℝ → ℂ := fun u => ((σ₀ - u : ℝ) : ℂ) + t * I with hp_def
  have hp_re : ∀ u, (p u).re = σ₀ - u := by intro u; simp [hp_def]
  have hp_im : ∀ u, (p u).im = t := by intro u; simp [hp_def]
  have hp_ne : ∀ u, p u ≠ 1 := by
    intro u h; apply ht; have := congrArg Complex.im h; rw [hp_im] at this; simpa using this
  have hp_reg : ∀ u ∈ Set.Icc (0 : ℝ) (σ₀ - σ), 1 - 2 * c / Real.log (|(p u).im| + 2) ≤ (p u).re := by
    intro u hu; rw [hp_re, hp_im]; linarith [hu.2]
  have hz : ∀ u ∈ Set.Icc (0 : ℝ) (σ₀ - σ), riemannZeta (p u) ≠ 0 :=
    fun u hu => hzf _ (hp_ne u) (hp_reg u hu)
  set g : ℝ → ℂ := fun u => (p u - 1) * riemannZeta (p u) with hg_def
  set f : ℝ → ℂ := fun u => (g u)⁻¹ with hf_def
  have hg_ne : ∀ u ∈ Set.Icc (0 : ℝ) (σ₀ - σ), g u ≠ 0 :=
    fun u hu => mul_ne_zero (sub_ne_zero.mpr (hp_ne u)) (hz u hu)
  have hpd : ∀ u, HasDerivAt p (-1) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => σ₀ - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub σ₀
    have h2 := (h1.ofReal_comp).add_const ((t : ℂ) * I)
    simpa [hp_def] using h2
  set f' : ℝ → ℂ := fun u =>
    -((-1) * riemannZeta (p u) + (p u - 1) * (deriv riemannZeta (p u) * (-1))) / (g u) ^ 2
    with hf'_def
  have hfd : ∀ u ∈ Set.Icc (0 : ℝ) (σ₀ - σ), HasDerivAt f (f' u) u := by
    intro u hu
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta (p u)) (p u) :=
      (differentiableAt_riemannZeta (hp_ne u)).hasDerivAt
    have hζp : HasDerivAt (fun v => riemannZeta (p v)) (deriv riemannZeta (p u) * (-1)) u :=
      hζ.comp u (hpd u)
    have hsub : HasDerivAt (fun v => p v - 1) (-1) u := (hpd u).sub_const 1
    have hgd : HasDerivAt g ((-1) * riemannZeta (p u) + (p u - 1) * (deriv riemannZeta (p u) * (-1))) u :=
      hsub.mul hζp
    exact hgd.inv (hg_ne u hu)
  have hf'_eq : ∀ u ∈ Set.Icc (0 : ℝ) (σ₀ - σ),
      f' u = f u * (deriv riemannZeta (p u) / riemannZeta (p u) + 1 / (p u - 1)) := by
    intro u hu
    have h1 : p u - 1 ≠ 0 := sub_ne_zero.mpr (hp_ne u)
    have h2 := hz u hu
    simp only [hf'_def, hf_def, hg_def]
    field_simp
    ring
  -- the initial value
  have hσ₀1 : σ₀ - 1 = c / L := by rw [hσ₀_def]; ring
  have hinit : ‖f 0‖ ≤ (L / c) * (1 + L / c) := by
    have hre0 : (p 0).re = σ₀ := by rw [hp_re]; ring
    have hgt : 1 < (p 0).re := by rw [hre0]; linarith
    have hn1 : c / L ≤ ‖p 0 - 1‖ := by
      have := Complex.abs_re_le_norm (p 0 - 1)
      rw [Complex.sub_re, hre0, Complex.one_re, hσ₀1, abs_of_pos hcL0] at this
      exact this
    have hz0 := inv_zeta_le hgt
    rw [hre0] at hz0
    have hq : σ₀ / (σ₀ - 1) = 1 + L / c := by
      rw [hσ₀1, hσ₀_def]; field_simp; ring
    rw [hq] at hz0
    have hf0 : ‖f 0‖ = ‖p 0 - 1‖⁻¹ * ‖(riemannZeta (p 0))⁻¹‖ := by
      simp only [hf_def, hg_def]; rw [mul_inv, norm_mul, norm_inv (p 0 - 1)]
    rw [hf0]
    have hpos : 0 < ‖p 0 - 1‖ := lt_of_lt_of_le hcL0 hn1
    have : ‖p 0 - 1‖⁻¹ ≤ L / c := by
      rw [inv_le_comm₀ hpos (div_pos hL0 hc), inv_div]; exact hn1
    calc ‖p 0 - 1‖⁻¹ * ‖(riemannZeta (p 0))⁻¹‖ ≤ (L / c) * ‖(riemannZeta (p 0))⁻¹‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ (L / c) * (1 + L / c) := mul_le_mul_of_nonneg_left hz0 (div_pos hL0 hc).le
  -- Grönwall
  have hb0 : 0 ≤ σ₀ - σ := by linarith
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := (L / c) * (1 + L / c))
    (K := C * L ^ 2) (ε := 0) (a := 0) (b := σ₀ - σ)
    (fun u hu => (hfd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hfd u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt) hinit
    (by
      intro u hu
      have hu' := Set.Ico_subset_Icc_self hu
      rw [hf'_eq u hu', norm_mul, add_zero, mul_comm (C * L ^ 2)]
      gcongr
      have := hLD (p u) (hp_ne u) (hp_reg u hu')
      rwa [hp_im] at this)
    (σ₀ - σ) ⟨hb0, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hGr
  -- identify the end point with `s`
  have hps : p (σ₀ - σ) = s := by
    apply Complex.ext <;> simp [hp_def, hσ_def, ht_def]
  have hfs : f (σ₀ - σ) = ((s - 1) * riemannZeta s)⁻¹ := by simp only [hf_def, hg_def, hps]
  rw [hfs] at hGr
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rw [← hps]; exact hp_ne _)
  -- `exp(C L² (σ₀ - σ)) ≤ y^{1/4}`
  have hexp : Real.exp (C * L ^ 2 * (σ₀ - σ)) ≤ y ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hy0]
    apply Real.exp_le_exp.mpr
    have h3 : σ₀ - σ ≤ 3 * c / L := by
      have : σ₀ - σ ≤ c / L + 2 * c / L := by rw [hσ₀_def]; linarith
      have e : c / L + 2 * c / L = 3 * c / L := by ring
      linarith
    calc C * L ^ 2 * (σ₀ - σ) ≤ C * L ^ 2 * (3 * c / L) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 3 * c * C * L := by field_simp
      _ ≤ L * (1 / 4) := by nlinarith
  -- `‖s - 1‖ ≤ y`
  have hs1y : ‖s - 1‖ ≤ y := by
    have := Complex.norm_le_abs_re_add_abs_im (s - 1)
    rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at this
    have hr : |σ - 1| ≤ 1 := by
      rw [abs_le]
      have : 2 * c / L ≤ 1 / 4 := by
        have e : 2 * c / L = 2 * (c / L) := by ring
        rw [e]; linarith
      constructor <;> linarith
    have : |s.re - 1| + |s.im| ≤ 1 + |t| := by rw [← hσ_def, ← ht_def]; linarith
    linarith
  have hδ : (L / c) * (1 + L / c) ≤ 128 / c ^ 2 * y ^ (1 / 4 : ℝ) := by
    have hLc : 1 ≤ L / c := by rw [le_div_iff₀ hc]; linarith
    have e : (L / c) * (1 + L / c) ≤ 2 * L ^ 2 / c ^ 2 := by
      have : (L / c) * (1 + L / c) ≤ (L / c) * (2 * (L / c)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
      have e2 : (L / c) * (2 * (L / c)) = 2 * L ^ 2 / c ^ 2 := by ring
      linarith
    have e3 : 2 * L ^ 2 / c ^ 2 ≤ 2 * (64 * y ^ (1 / 4 : ℝ)) / c ^ 2 := by gcongr
    have e4 : 2 * (64 * y ^ (1 / 4 : ℝ)) / c ^ 2 = 128 / c ^ 2 * y ^ (1 / 4 : ℝ) := by ring
    linarith
  -- assemble
  have hkey : ‖(riemannZeta s)⁻¹‖ = ‖s - 1‖ * ‖((s - 1) * riemannZeta s)⁻¹‖ := by
    rw [mul_inv, norm_mul, ← mul_assoc, norm_inv (s - 1), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs1),
      one_mul]
  have hpow : y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) = y ^ (3 / 2 : ℝ) := by
    have e1 : y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) = y ^ (1 : ℝ) * y ^ ((1 / 4 : ℝ) + 1 / 4) := by
      rw [Real.rpow_one, Real.rpow_add hy0]
    rw [e1, ← Real.rpow_add hy0]; norm_num
  rw [hkey]
  calc ‖s - 1‖ * ‖((s - 1) * riemannZeta s)⁻¹‖
      ≤ y * ((L / c) * (1 + L / c) * Real.exp (C * L ^ 2 * (σ₀ - σ))) :=
        mul_le_mul hs1y hGr (norm_nonneg _) hy0.le
    _ ≤ y * (128 / c ^ 2 * y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) := by
        gcongr
    _ = 128 / c ^ 2 * (y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ))) := by ring
    _ = 128 / c ^ 2 * y ^ (3 / 2 : ℝ) := by rw [hpow]

end P246oZetaInv

open P246oZetaInv in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_zeta_inv :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ K * (|s.im| + 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨c₀, hc₀, hzf⟩ := SWPort.Davenport.zeta_zero_free_region
  obtain ⟨C, hC, hLD⟩ := SWPort.Davenport.logDeriv_LFunction_region_bound c₀ hc₀
  have hE : SWPort.Davenport.IsExceptionalSet c₀ (1 : DirichletCharacter ℂ 1) (∅ : Set ℂ) := by
    refine ⟨Set.subsingleton_empty, fun z hz => absurd hz (Set.notMem_empty z), ?_⟩
    intro s hs hreg _
    rw [DirichletCharacter.LFunction_modOne_eq]
    apply hzf s hs
    simpa [SWPort.Davenport.InRegion, SWPort.Davenport.regionBoundary] using hreg
  have hLD1 := (hLD 1 (1 : DirichletCharacter ℂ 1) ∅ hE).2
  set c : ℝ := min (min (c₀ / 8) (1 / (12 * C))) (1 / 16) with hc_def
  have hc : 0 < c := by positivity
  have hc8 : c ≤ c₀ / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc12 : c ≤ 1 / (12 * C) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc16 : c ≤ 1 / 16 := min_le_right _ _
  have hcC : 12 * c * C ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc12 (by positivity : (0 : ℝ) ≤ 12 * C)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLpos : ∀ s : ℂ, Real.log 2 ≤ Real.log (|s.im| + 2) := fun s =>
    Real.log_le_log (by norm_num) (by have := abs_nonneg s.im; linarith)
  -- the region of width `2c` lies in both regions of the imported theorems
  have hwide : ∀ s : ℂ, 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re →
      1 - c₀ / 4 / Real.log (|s.im| + 2) ≤ s.re ∧ 3 / 4 ≤ s.re ∧
      1 - c₀ / Real.log (|s.im| + 2) ≤ s.re := by
    intro s hs
    have hL := hLpos s
    have hL0 : 0 < Real.log (|s.im| + 2) := by linarith
    have a1 : 2 * c / Real.log (|s.im| + 2) ≤ c₀ / 4 / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right (by linarith) hL0.le
    have a2 : c₀ / 4 / Real.log (|s.im| + 2) ≤ c₀ / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right (by linarith) hL0.le
    have a3 : 2 * c / Real.log (|s.im| + 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ hL0]; nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩
  have hzf2 : ∀ s : ℂ, s ≠ 1 → 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0 :=
    fun s hs h => hzf s hs (hwide s h).2.2
  have hLD2 : ∀ s : ℂ, s ≠ 1 → 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re →
      ‖deriv riemannZeta s / riemannZeta s + 1 / (s - 1)‖ ≤ C * Real.log (|s.im| + 2) ^ 2 := by
    intro s hs h
    have hw := hwide s h
    have := hLD1 s (by simpa [SWPort.Davenport.InRegion, SWPort.Davenport.regionBoundary] using hw.1)
      hw.2.1 hs (Set.notMem_empty s)
    simpa [DirichletCharacter.LFunction_modOne_eq] using this
  set K₀ : ℝ := 128 / c ^ 2 with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  refine ⟨c, K₀ * 3 ^ (3 / 2 : ℝ), hc, by positivity, ?_⟩
  intro s hs hreg
  have hreg2 : 1 - 2 * c / Real.log (|s.im| + 2) ≤ s.re := by
    have hL0 : 0 < Real.log (|s.im| + 2) := by linarith [hLpos s]
    have : c / Real.log (|s.im| + 2) ≤ 2 * c / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith
  refine ⟨hzf2 s hs hreg2, ?_⟩
  have h3 : (1 : ℝ) ≤ 3 ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hy1 : (1 : ℝ) ≤ (|s.im| + 2) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by have := abs_nonneg s.im; linarith) (by norm_num)
  by_cases ht : s.im ≠ 0
  · have := main_bound hc hC hc16 hcC hzf2 hLD2 s ht hreg2
    calc ‖(riemannZeta s)⁻¹‖ ≤ K₀ * (|s.im| + 2) ^ (3 / 2 : ℝ) := this
      _ ≤ K₀ * 3 ^ (3 / 2 : ℝ) * (|s.im| + 2) ^ (3 / 2 : ℝ) := by
          have : 0 ≤ K₀ * (|s.im| + 2) ^ (3 / 2 : ℝ) := by positivity
          nlinarith
  · -- on the real axis: approach `s` from above
    push_neg at ht
    set σ := s.re with hσ
    have hsσ : s = (σ : ℂ) := by apply Complex.ext <;> simp [hσ, ht]
    set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
    set sn : ℕ → ℂ := fun n => (σ : ℂ) + (r n : ℂ) * I with hsn
    have hsn_im : ∀ n, (sn n).im = r n := by
      intro n
      simp only [hsn, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]; ring
    have hsn_re : ∀ n, (sn n).re = σ := by
      intro n
      simp only [hsn, Complex.add_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]; ring
    have hpos : ∀ n : ℕ, (0 : ℝ) < r n := fun n => by simp only [hr]; positivity
    have hle1 : ∀ n : ℕ, r n ≤ 1 := fun n => by
      simp only [hr]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hbound : ∀ n, ‖(riemannZeta (sn n))⁻¹‖ ≤ K₀ * 3 ^ (3 / 2 : ℝ) := by
      intro n
      have him : (sn n).im ≠ 0 := by rw [hsn_im]; exact (hpos n).ne'
      have hreg' : 1 - 2 * c / Real.log (|(sn n).im| + 2) ≤ (sn n).re := by
        rw [hsn_re, hsn_im, abs_of_pos (hpos n)]
        rw [ht, abs_zero, zero_add] at hreg
        have hl2 : Real.log (r n + 2) ≤ Real.log 3 :=
          Real.log_le_log (by linarith [hpos n]) (by linarith [hle1 n])
        have hl0 : 0 < Real.log (r n + 2) :=
          Real.log_pos (by linarith [hpos n])
        have hl3 : Real.log 3 ≤ 2 * Real.log 2 := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          exact Real.log_le_log (by norm_num) (by norm_num)
        have hlog2pos : 0 < Real.log 2 := by linarith
        have : c / Real.log 2 ≤ 2 * c / Real.log (r n + 2) := by
          rw [div_le_div_iff₀ hlog2pos hl0]; nlinarith
        linarith
      have hne : sn n ≠ 1 := by
        intro h; apply him; rw [h]; simp
      have := main_bound hc hC hc16 hcC hzf2 hLD2 (sn n) him hreg'
      have hy3 : (|(sn n).im| + 2) ^ (3 / 2 : ℝ) ≤ 3 ^ (3 / 2 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        rw [hsn_im, abs_of_pos (hpos n)]; linarith [hle1 n]
      calc ‖(riemannZeta (sn n))⁻¹‖ ≤ K₀ * (|(sn n).im| + 2) ^ (3 / 2 : ℝ) := this
        _ ≤ K₀ * 3 ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hy3 hK₀pos.le
    have hlim : Filter.Tendsto sn Filter.atTop (nhds (σ : ℂ)) := by
      have h1 : Filter.Tendsto r Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const I
      have h3 := h2.const_add (σ : ℂ)
      simpa [hsn, Function.comp_def] using h3
    have hs1 : (σ : ℂ) ≠ 1 := by rw [← hsσ]; exact hs
    have hζ0 : riemannZeta (σ : ℂ) ≠ 0 := by rw [← hsσ]; exact hzf2 s hs hreg2
    have hcont : ContinuousAt (fun z => ‖(riemannZeta z)⁻¹‖) (σ : ℂ) :=
      ((differentiableAt_riemannZeta hs1).continuousAt.inv₀ hζ0).norm
    have hlim2 := hcont.tendsto.comp hlim
    have hfin : ‖(riemannZeta (σ : ℂ))⁻¹‖ ≤ K₀ * 3 ^ (3 / 2 : ℝ) :=
      le_of_tendsto' hlim2 (fun n => hbound n)
    rw [hsσ]
    calc ‖(riemannZeta (σ : ℂ))⁻¹‖ ≤ K₀ * 3 ^ (3 / 2 : ℝ) := hfin
      _ ≤ K₀ * 3 ^ (3 / 2 : ℝ) * (|(σ : ℂ).im| + 2) ^ (3 / 2 : ℝ) := by
          have hy1' : (1 : ℝ) ≤ (|(σ : ℂ).im| + 2) ^ (3 / 2 : ℝ) :=
            Real.one_le_rpow (by simp) (by norm_num)
          have : 0 ≤ K₀ * 3 ^ (3 / 2 : ℝ) := by positivity
          nlinarith
