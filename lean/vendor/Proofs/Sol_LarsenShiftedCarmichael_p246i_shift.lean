/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_shift`, Prove2Me theorem 0d59f7a4-cde5-5fee-b868-f4e379cb4022
  https://prove2.me/theorems/0d59f7a4-cde5-5fee-b868-f4e379cb4022
Submission db3e1bb2-0098-44a1-afe8-f691ec7a1387 by vincentmele,
  submitted 2026-12-30 07:14 UTC, accepted 2026-12-30 07:17 UTC.
Statement by vincentmele, published 2026-12-30 07:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 07:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_shift`;
  32 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# Shifting the line of integration across the poles at `1` and `0`

`f(s) = y^{s+n} R(s) / ((s-1) s (s+1) ⋯ (s+n))`, `R` entire with `‖R(σ+it)‖ ≤ C|t|^A` (`A < n+1`) on
`c ≤ σ ≤ 2`, `|t| ≥ 1`, `-1 < c < 0`. With `h(s) = y^{s+n} R(s)/((s+1)⋯(s+n))`,
`f = G + h(1)/(s-1) - h(0)/s`, `G = dslope h 1 - dslope h 0` holomorphic on `Re s > -1`.
Cauchy's theorem for `G` on `[c, 2] × [-T, T]`, `∫_{-T}^{T} dt/(α + it) = 2 arctan(T/α)`, and `T → ∞` give
`∫ f(2+it) dt = 2π (h(1) - h(0)) + ∫ f(c+it) dt`, with `h(1) = y^{n+1}R(1)/(n+1)!`, `h(0) = y^n R(0)/n!`.
-/

open Complex MeasureTheory Set Filter Topology

namespace P246iShift

/-- `(s+1) ⋯ (s+n)`. -/
private noncomputable def Q (n : ℕ) (s : ℂ) : ℂ := ∏ j ∈ Finset.range n, (s + ((j + 1 : ℕ) : ℂ))

private lemma prod_eq (n : ℕ) (s : ℂ) : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) = s * Q n s := by
  unfold Q; rw [Finset.prod_range_succ']; push_cast; simp only [add_zero]; ring

private lemma Q_ne_zero (n : ℕ) {s : ℂ} (hs : -1 < s.re) : Q n s ≠ 0 := by
  unfold Q; rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h; simp at this
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

private lemma Q_diff (n : ℕ) : Differentiable ℂ (Q n) := by unfold Q; fun_prop

private lemma Q_one (n : ℕ) : Q n 1 = ((n + 1).factorial : ℂ) := by
  unfold Q
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]; push_cast; ring

private lemma Q_zero (n : ℕ) : Q n 0 = (n.factorial : ℂ) := by
  unfold Q
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ n]; push_cast; ring

/-- `‖Q n s‖ ≥ |Im s|^n` for `Re s > -1`. -/
private lemma norm_Q_ge (n : ℕ) {s : ℂ} (_hs : -1 < s.re) : |s.im| ^ n ≤ ‖Q n s‖ := by
  unfold Q; rw [norm_prod]
  calc |s.im| ^ n = ∏ _j ∈ Finset.range n, |s.im| := by simp
    _ ≤ ∏ j ∈ Finset.range n, ‖s + ((j + 1 : ℕ) : ℂ)‖ := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j _
        have : (s + ((j + 1 : ℕ) : ℂ)).im = s.im := by simp
        rw [← this]; exact abs_im_le_norm _

/-- `∫_{-T}^{T} dt/(α + it) = 2 arctan(T/α)` for real `α ≠ 0`. -/
private lemma integral_inv_line (α T : ℝ) (hα : α ≠ 0) :
    ∫ t in (-T)..T, (1 : ℂ) / ((α : ℂ) + t * I) = ((2 * Real.arctan (T / α) : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ, (1 : ℂ) / ((α : ℂ) + t * I) =
      ((α / (α ^ 2 + t ^ 2) : ℝ) : ℂ) - ((t / (α ^ 2 + t ^ 2) : ℝ) : ℂ) * I := by
    intro t
    have hden : (α : ℂ) + t * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hα this
    have hr : (α ^ 2 + t ^ 2 : ℝ) ≠ 0 := by
      have h1 := sq_pos_of_ne_zero hα; have h2 := sq_nonneg t; exact ne_of_gt (by linarith)
    have hr' : ((α : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hr
    rw [div_eq_iff hden]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  · -- the odd part vanishes
    have hodd : ∫ t in (-T)..T, t / (α ^ 2 + t ^ 2) = 0 := by
      have := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t : ℝ => t / (α ^ 2 + t ^ 2))
      simp only [neg_neg, neg_sq] at this
      have h2 : ∫ t in (-T)..T, -t / (α ^ 2 + t ^ 2) = -∫ t in (-T)..T, t / (α ^ 2 + t ^ 2) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
      rw [h2] at this
      linarith
    -- the even part
    have heven : ∫ t in (-T)..T, α / (α ^ 2 + t ^ 2) = 2 * Real.arctan (T / α) := by
      have hsub : ∀ t : ℝ, α / (α ^ 2 + t ^ 2) = (1 / α) * (1 + (t / α) ^ 2)⁻¹ := by
        intro t
        have : α ^ 2 + t ^ 2 ≠ 0 := by
          have h1 := sq_pos_of_ne_zero hα; have h2 := sq_nonneg t; exact ne_of_gt (by linarith)
        field_simp
      simp_rw [hsub]
      rw [intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_div (a := -T) (b := T) (fun x : ℝ => (1 + x ^ 2)⁻¹) hα
      rw [this, integral_inv_one_add_sq, neg_div, Real.arctan_neg]
      field_simp
      ring
    rw [hodd, heven]; push_cast; ring
  · exact (continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun t => by show α ^ 2 + t ^ 2 ≠ 0; have h1 := sq_pos_of_ne_zero hα; have h2 := sq_nonneg t
                   exact ne_of_gt (by linarith)))).intervalIntegrable _ _
  · exact ((continuous_ofReal.comp (continuous_id.div (continuous_const.add (continuous_pow 2))
      (fun t => by show α ^ 2 + t ^ 2 ≠ 0; have h1 := sq_pos_of_ne_zero hα; have h2 := sq_nonneg t
                   exact ne_of_gt (by linarith)))).mul continuous_const).intervalIntegrable _ _

private lemma tendsto_arctan_div (α : ℝ) (hα : α ≠ 0) :
    Tendsto (fun T : ℝ => 2 * Real.arctan (T / α)) atTop (𝓝 (if 0 < α then Real.pi else -Real.pi)) := by
  split_ifs with h
  · have h1 : Tendsto (fun T : ℝ => T / α) atTop atTop := tendsto_id.atTop_div_const h
    have h2 := ((Real.tendsto_arctan_atTop.comp h1).mono_right nhdsWithin_le_nhds).const_mul 2
    rw [show 2 * (Real.pi / 2) = Real.pi by ring] at h2
    exact h2
  · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp h) hα
    have h1 : Tendsto (fun T : ℝ => T / α) atTop atBot := tendsto_id.atTop_div_const_of_neg hneg
    have h2 := ((Real.tendsto_arctan_atBot.comp h1).mono_right nhdsWithin_le_nhds).const_mul 2
    rw [show 2 * (-(Real.pi / 2)) = -Real.pi by ring] at h2
    exact h2


variable (n : ℕ) (R : ℂ → ℂ) (y : ℝ)

/-- `h(s) = y^{s+n} R(s) / ((s+1)⋯(s+n))`. -/
private noncomputable def hh (s : ℂ) : ℂ := (y : ℂ) ^ (s + n) * R s / Q n s

/-- The integrand `y^{s+n} R(s) / ((s-1) s (s+1) ⋯ (s+n))`. -/
private noncomputable def ff (s : ℂ) : ℂ :=
  (y : ℂ) ^ (s + n) * R s / ((s - 1) * ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))

/-- `G = dslope h 1 - dslope h 0`. -/
private noncomputable def GG (s : ℂ) : ℂ := dslope (hh n R y) 1 s - dslope (hh n R y) 0 s

/-- The half plane `Re s > -1`. -/
private def U : Set ℂ := {s | -1 < s.re}

private lemma U_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re

private lemma hh_diff (hy : 0 < y) (hR : Differentiable ℂ R) : DifferentiableOn ℂ (hh n R y) U := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold hh
  apply DifferentiableAt.div
  · apply DifferentiableAt.mul
    · exact DifferentiableAt.const_cpow (f := fun s : ℂ => s + (n : ℂ)) (by fun_prop) (Or.inl hy0)
    · exact hR s
  · exact (Q_diff n) s
  · exact Q_ne_zero n hs

private lemma GG_diff (hy : 0 < y) (hR : Differentiable ℂ R) : DifferentiableOn ℂ (GG n R y) U := by
  have h := hh_diff n R y hy hR
  have h1 : U ∈ 𝓝 (1 : ℂ) := U_open.mem_nhds (by show (-1 : ℝ) < (1 : ℂ).re; norm_num)
  have h0 : U ∈ 𝓝 (0 : ℂ) := U_open.mem_nhds (by show (-1 : ℝ) < (0 : ℂ).re; norm_num)
  exact ((differentiableOn_dslope h1).2 h).sub ((differentiableOn_dslope h0).2 h)

private lemma ff_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : -1 < s.re) :
    ff n R y s = GG n R y s + hh n R y 1 / (s - 1) - hh n R y 0 / s := by
  have hQ := Q_ne_zero n hre
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold GG
  rw [dslope_of_ne _ hs1, dslope_of_ne _ hs0, slope_def_field, slope_def_field]
  unfold ff
  rw [prod_eq]
  have e : hh n R y s = (y : ℂ) ^ (s + n) * R s / Q n s := rfl
  rw [e, sub_zero]
  field_simp
  ring

private lemma ff_bound (hy : 0 < y) {c C A : ℝ} (hc0 : -1 < c)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A)
    {s : ℂ} (h1 : c ≤ s.re) (h2 : s.re ≤ 2) (hT : 1 ≤ |s.im|) :
    ‖ff n R y s‖ ≤ (y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ))) * C * (|s.im| ^ A / |s.im| ^ (n + 2)) := by
  have hpos : 0 < |s.im| := by linarith
  have hre : -1 < s.re := by linarith
  have hY0 : 0 ≤ y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ)) := by positivity
  have hY : ‖(y : ℂ) ^ (s + n)‖ ≤ y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have e : (s + (n : ℂ)).re = s.re + n := by simp
    rw [e]
    rcases le_or_gt 1 y with hy1 | hy1
    · have := Real.rpow_le_rpow_of_exponent_le hy1 (show s.re + n ≤ 2 + n by linarith)
      have := Real.rpow_nonneg hy.le (c + (n : ℝ))
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge hy hy1.le (show c + n ≤ s.re + n by linarith)
      have := Real.rpow_nonneg hy.le (2 + (n : ℝ))
      linarith
  have hRb := hgr s h1 h2 hT
  have hCT : 0 ≤ C * |s.im| ^ A := (norm_nonneg _).trans hRb
  have n1 : |s.im| ≤ ‖s - 1‖ := by
    have := abs_im_le_norm (s - 1); simpa using this
  have n0 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have nQ := norm_Q_ge n hre
  unfold ff
  rw [prod_eq, norm_div, norm_mul, norm_mul, norm_mul]
  have hnum : ‖(y : ℂ) ^ (s + n)‖ * ‖R s‖ ≤ (y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ))) * (C * |s.im| ^ A) :=
    mul_le_mul hY hRb (norm_nonneg _) hY0
  have hden : |s.im| * (|s.im| * |s.im| ^ n) ≤ ‖s - 1‖ * (‖s‖ * ‖Q n s‖) :=
    mul_le_mul n1 (mul_le_mul n0 nQ (by positivity) (norm_nonneg _)) (by positivity) (norm_nonneg _)
  calc _ ≤ (y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ))) * (C * |s.im| ^ A) / (|s.im| * (|s.im| * |s.im| ^ n)) :=
        div_le_div₀ (mul_nonneg hY0 hCT) hnum (by positivity) hden
    _ = _ := by ring

private lemma GG_bound (hy : 0 < y) {c C A : ℝ} (hc0 : -1 < c)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A)
    {s : ℂ} (h1 : c ≤ s.re) (h2 : s.re ≤ 2) (hT : 1 ≤ |s.im|) :
    ‖GG n R y s‖ ≤ (y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ))) * C * (|s.im| ^ A / |s.im| ^ (n + 2)) +
      (‖hh n R y 1‖ + ‖hh n R y 0‖) / |s.im| := by
  have hpos : 0 < |s.im| := by linarith
  have him : s.im ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hs0 : s ≠ 0 := by intro h; apply him; rw [h]; simp
  have hs1 : s ≠ 1 := by intro h; apply him; rw [h]; simp
  have hre : -1 < s.re := by linarith
  have eG : GG n R y s = ff n R y s - hh n R y 1 / (s - 1) + hh n R y 0 / s := by
    rw [ff_eq n R y hs0 hs1 hre]; ring
  rw [eG]
  have n1 : |s.im| ≤ ‖s - 1‖ := by
    have := abs_im_le_norm (s - 1); simpa using this
  have n0 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have hb1 : ‖hh n R y 1‖ / ‖s - 1‖ ≤ ‖hh n R y 1‖ / |s.im| := by gcongr
  have hb0 : ‖hh n R y 0‖ / ‖s‖ ≤ ‖hh n R y 0‖ / |s.im| := by gcongr
  calc _ ≤ ‖ff n R y s‖ + ‖hh n R y 1 / (s - 1)‖ + ‖hh n R y 0 / s‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ = ‖ff n R y s‖ + ‖hh n R y 1‖ / ‖s - 1‖ + ‖hh n R y 0‖ / ‖s‖ := by rw [norm_div, norm_div]
    _ ≤ _ := by
        rw [add_div, ← add_assoc]
        exact add_le_add (add_le_add (ff_bound n R y hy hc0 hgr h1 h2 hT) hb1) hb0

private lemma rpow_ratio (A : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ A / u ^ (n + 2) = u ^ (-((n : ℝ) + 2 - A)) := by
  rw [show -((n : ℝ) + 2 - A) = A - ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub hu,
    Real.rpow_natCast]

private lemma phi_eq (r u : ℝ) (hu : 0 ≤ u) : (2 : ℝ) ^ r * (1 + u) ^ (-r) = (2 / (1 + u)) ^ r := by
  rw [Real.rpow_neg (by linarith), Real.div_rpow (by norm_num) (by linarith), div_eq_mul_inv]

private lemma cinv (α : ℝ) (hα : α ≠ 0) : Continuous (fun t : ℝ => (1 : ℂ) / ((α : ℂ) + t * I)) :=
  continuous_const.div (by fun_prop)
    (fun t h => by have := congrArg Complex.re h; simp at this; exact hα this)

private lemma lineG_cont (hy : 0 < y) (hR : Differentiable ℂ R) {σ : ℝ} (hσ : -1 < σ) :
    Continuous (fun t : ℝ => GG n R y (σ + t * I)) :=
  (GG_diff n R y hy hR).continuousOn.comp_continuous (by fun_prop)
    (fun t => by show (-1 : ℝ) < ((σ : ℂ) + t * I).re; simp; linarith)

private lemma line_pt {σ : ℝ} (hσ : -1 < σ) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (t : ℝ) :
    ff n R y (σ + t * I) = GG n R y (σ + t * I) + hh n R y 1 * (1 / (((σ - 1 : ℝ) : ℂ) + t * I))
      - hh n R y 0 * (1 / ((σ : ℂ) + t * I)) := by
  have hs0 : (σ : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hσ0 this
  have hs1 : (σ : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hσ1 this
  rw [ff_eq n R y hs0 hs1 (by simp; linarith)]
  push_cast
  rw [show (σ : ℂ) - 1 + t * I = σ + t * I - 1 by ring]
  ring

private lemma line_cont (hy : 0 < y) (hR : Differentiable ℂ R) {σ : ℝ} (hσ : -1 < σ) (hσ0 : σ ≠ 0)
    (hσ1 : σ ≠ 1) : Continuous (fun t : ℝ => ff n R y (σ + t * I)) := by
  rw [show (fun t : ℝ => ff n R y (σ + t * I)) = fun t : ℝ => GG n R y (σ + t * I) +
      hh n R y 1 * (1 / (((σ - 1 : ℝ) : ℂ) + t * I)) - hh n R y 0 * (1 / ((σ : ℂ) + t * I))
    from funext (line_pt n R y hσ hσ0 hσ1)]
  exact ((lineG_cont n R y hy hR hσ).add (continuous_const.mul (cinv _ (sub_ne_zero.mpr hσ1)))).sub
    (continuous_const.mul (cinv _ hσ0))

private lemma line_integrable (hy : 0 < y) (hR : Differentiable ℂ R) {c C A : ℝ} (hc0 : -1 < c)
    (hA : A < (n : ℝ) + 1)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A)
    {σ : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hcσ : c ≤ σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => ff n R y (σ + t * I)) := by
  have hσ : -1 < σ := by linarith
  have hcont := line_cont n R y hy hR hσ hσ0 hσ1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-1 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hC : 0 ≤ C := by
    have h := hgr (2 + I) (by simp; linarith) (by simp) (by simp)
    rw [show |(2 + I : ℂ).im| = 1 by simp, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ)) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (n : ℝ) + 2 - A := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hrdef]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hint : Integrable (fun t : ℝ => (Y * C + M) * (2 / (1 + |t|)) ^ r) := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simp; linarith)).const_mul
      ((Y * C + M) * 2 ^ r)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs]
    rw [mul_assoc, phi_eq _ _ (abs_nonneg t)]
  refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1pos : 0 < 1 + |t| := by positivity
  have hΦ0 : 0 ≤ (2 / (1 + |t|)) ^ r := by positivity
  have hYC : 0 ≤ Y * C := mul_nonneg hY0 hC
  by_cases ht : 1 ≤ |t|
  · have him : ((σ : ℂ) + t * I).im = t := by simp
    have hb := ff_bound n R y hy hc0 hgr (s := σ + t * I) (by simp; linarith) (by simp; linarith)
      (by rw [him]; exact ht)
    rw [him, rpow_ratio A n (by linarith), ← hrdef, ← hYdef] at hb
    have htr : |t| ^ (-r) ≤ (2 / (1 + |t|)) ^ r := by
      rw [Real.rpow_neg (abs_nonneg t), ← Real.inv_rpow (abs_nonneg t)]
      apply Real.rpow_le_rpow (inv_nonneg.2 (abs_nonneg t)) _ hr0
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) h1pos]
      linarith
    have := mul_le_mul_of_nonneg_left htr hYC
    nlinarith [mul_nonneg hM0 hΦ0]
  · have htI : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (not_le.mp ht))
    have hb := hM t htI
    have hΦ1 : 1 ≤ (2 / (1 + |t|)) ^ r := by
      apply Real.one_le_rpow _ hr0
      rw [one_le_div h1pos]; linarith [not_le.mp ht]
    nlinarith [mul_le_mul_of_nonneg_left hΦ1 hM0, mul_nonneg hYC hΦ0]

private lemma line_split (hy : 0 < y) (hR : Differentiable ℂ R) {σ : ℝ} (hσ : -1 < σ) (hσ0 : σ ≠ 0)
    (hσ1 : σ ≠ 1) (T : ℝ) :
    ∫ t in (-T)..T, ff n R y (σ + t * I) =
      (∫ t in (-T)..T, GG n R y (σ + t * I)) + hh n R y 1 * ((2 * Real.arctan (T / (σ - 1)) : ℝ) : ℂ)
        - hh n R y 0 * ((2 * Real.arctan (T / σ) : ℝ) : ℂ) := by
  have iG := (lineG_cont n R y hy hR hσ).intervalIntegrable (μ := volume) (-T) T
  have i1 : IntervalIntegrable (fun t : ℝ => hh n R y 1 * (1 / (((σ - 1 : ℝ) : ℂ) + t * I))) volume
      (-T) T := (continuous_const.mul (cinv (σ - 1) (sub_ne_zero.mpr hσ1))).intervalIntegrable _ _
  have i0 : IntervalIntegrable (fun t : ℝ => hh n R y 0 * (1 / ((σ : ℂ) + t * I))) volume (-T) T :=
    (continuous_const.mul (cinv σ hσ0)).intervalIntegrable _ _
  simp_rw [line_pt n R y hσ hσ0 hσ1]
  rw [intervalIntegral.integral_sub (iG.add i1) i0, intervalIntegral.integral_add iG i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_line _ _ (sub_ne_zero.mpr hσ1), integral_inv_line _ _ hσ0]

private lemma alg {a1 a2 w2 wc : ℂ} (h : a1 - a2 + I * w2 - I * wc = 0) : w2 - wc = I * (a1 - a2) := by
  linear_combination (-I) * h + (w2 - wc) * Complex.I_sq

private lemma rect (hy : 0 < y) (hR : Differentiable ℂ R) {c : ℝ} (hc0 : -1 < c) (hc2 : c ≤ 2) (T : ℝ) :
    (∫ t in (-T)..T, GG n R y (((2 : ℝ) : ℂ) + t * I)) - (∫ t in (-T)..T, GG n R y (c + t * I)) =
      I * ((∫ x in c..(2 : ℝ), GG n R y (x + ((-T : ℝ) : ℂ) * I)) -
        ∫ x in c..(2 : ℝ), GG n R y (x + (T : ℂ) * I)) := by
  have hd : DifferentiableOn ℂ (GG n R y) (Set.uIcc c 2 ×ℂ Set.uIcc (-T) T) := by
    refine (GG_diff n R y hy hR).mono ?_
    intro s hs
    have h1 := (Complex.mem_reProdIm.mp hs).1
    rw [Set.uIcc_of_le hc2] at h1
    show -1 < s.re
    linarith [(Set.mem_Icc.mp h1).1]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (GG n R y) ⟨c, -T⟩ ⟨2, T⟩ hd
  simp only [smul_eq_mul] at h
  exact alg h

private lemma horiz_tendsto (hy : 0 < y) {c C A : ℝ} (hc0 : -1 < c) (hc2 : c < 2)
    (hA : A < (n : ℝ) + 1)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A) :
    Tendsto (fun T : ℝ => (∫ x in c..(2 : ℝ), GG n R y (x + ((-T : ℝ) : ℂ) * I)) -
      ∫ x in c..(2 : ℝ), GG n R y (x + (T : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = y ^ (c + (n : ℝ)) + y ^ (2 + (n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖hh n R y 1‖ + ‖hh n R y 0‖ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (n : ℝ) + 2 - A := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; linarith
  have hB : Tendsto (fun T : ℝ => 2 * ((Y * C * T ^ (-r) + K / T) * (2 - c))) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop hr
    have h2 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have := (((h1.const_mul (Y * C)).add (h2.const_mul K)).mul_const (2 - c)).const_mul 2
    simp only [mul_zero, add_zero, zero_mul] at this
    refine this.congr' ?_
    filter_upwards with T
    rw [div_eq_mul_inv]
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hb : ∀ τ : ℝ, |τ| = T → ‖∫ x in c..(2 : ℝ), GG n R y (x + (τ : ℂ) * I)‖ ≤
      (Y * C * T ^ (-r) + K / T) * (2 - c) := by
    intro τ hτ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := 2)
      (C := Y * C * T ^ (-r) + K / T) (f := fun x : ℝ => GG n R y (x + (τ : ℂ) * I)) ?_
    · rwa [abs_of_pos (by linarith : (0 : ℝ) < 2 - c)] at this
    intro x hx
    rw [Set.uIoc_of_le hc2.le] at hx
    have him : ((x : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hg := GG_bound n R y hy hc0 hgr (s := x + τ * I) (by simp; linarith [hx.1])
      (by simp; linarith [hx.2]) (by rw [him, hτ]; exact hT)
    rw [him, hτ, rpow_ratio A n (by linarith), ← hrdef, ← hYdef, ← hKdef] at hg
    exact hg
  calc _ ≤ ‖∫ x in c..(2 : ℝ), GG n R y (x + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ x in c..(2 : ℝ), GG n R y (x + (T : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ (Y * C * T ^ (-r) + K / T) * (2 - c) + (Y * C * T ^ (-r) + K / T) * (2 - c) :=
        add_le_add (hb (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
          (hb T (abs_of_pos (by linarith)))
    _ = _ := by ring

private lemma ofR {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun T => ((f T : ℝ) : ℂ)) atTop (𝓝 (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto a).comp h

private theorem key (hy : 0 < y) (hR : Differentiable ℂ R) {c C A : ℝ} (hc0 : -1 < c) (hc1 : c < 0)
    (hA : A < (n : ℝ) + 1)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A) :
    ∫ t : ℝ, ff n R y (((2 : ℝ) : ℂ) + t * I) =
      2 * (Real.pi : ℂ) * (hh n R y 1 - hh n R y 0) + ∫ t : ℝ, ff n R y (c + t * I) := by
  have i2 := line_integrable n R y hy hR hc0 hA hgr (σ := 2) (by norm_num) (by norm_num)
    (by linarith) le_rfl
  have ic := line_integrable n R y hy hR hc0 hA hgr (σ := c) hc1.ne (by linarith : c < 1).ne
    le_rfl (by linarith)
  have hlim1 : Tendsto (fun T : ℝ => (∫ t in (-T)..T, ff n R y (((2 : ℝ) : ℂ) + t * I)) -
      ∫ t in (-T)..T, ff n R y (c + t * I)) atTop
      (𝓝 ((∫ t : ℝ, ff n R y (((2 : ℝ) : ℂ) + t * I)) - ∫ t : ℝ, ff n R y (c + t * I))) :=
    (intervalIntegral_tendsto_integral i2 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral ic tendsto_neg_atTop_atBot tendsto_id)
  have hlim2 : Tendsto (fun T : ℝ => (∫ t in (-T)..T, ff n R y (((2 : ℝ) : ℂ) + t * I)) -
      ∫ t in (-T)..T, ff n R y (c + t * I)) atTop
      (𝓝 (2 * (Real.pi : ℂ) * (hh n R y 1 - hh n R y 0))) := by
    have e : ∀ T : ℝ, (∫ t in (-T)..T, ff n R y (((2 : ℝ) : ℂ) + t * I)) -
        ∫ t in (-T)..T, ff n R y (c + t * I) =
        I * ((∫ x in c..(2 : ℝ), GG n R y (x + ((-T : ℝ) : ℂ) * I)) -
          ∫ x in c..(2 : ℝ), GG n R y (x + (T : ℂ) * I)) +
        (hh n R y 1 * (((2 * Real.arctan (T / ((2 : ℝ) - 1)) : ℝ) : ℂ) -
            ((2 * Real.arctan (T / (c - 1)) : ℝ) : ℂ)) -
          hh n R y 0 * (((2 * Real.arctan (T / (2 : ℝ)) : ℝ) : ℂ) -
            ((2 * Real.arctan (T / c) : ℝ) : ℂ))) := by
      intro T
      rw [line_split n R y hy hR (σ := 2) (by norm_num) (by norm_num) (by norm_num) T,
        line_split n R y hy hR (σ := c) hc0 hc1.ne (by linarith : c < 1).ne T]
      have := rect n R y hy hR hc0 (by linarith) T
      linear_combination this
    refine Tendsto.congr (fun T => (e T).symm) ?_
    have hH := horiz_tendsto n R y hy hc0 (by linarith : c < 2) hA hgr
    have ha2 := tendsto_arctan_div ((2 : ℝ) - 1) (by norm_num)
    have hac := tendsto_arctan_div (c - 1) (by linarith : c - 1 < 0).ne
    have hb2 := tendsto_arctan_div (2 : ℝ) (by norm_num)
    have hbc := tendsto_arctan_div c hc1.ne
    rw [if_pos (by norm_num : (0 : ℝ) < 2 - 1)] at ha2
    rw [if_pos (by norm_num : (0 : ℝ) < 2)] at hb2
    rw [if_neg (not_lt.mpr (by linarith : c - 1 ≤ 0))] at hac
    rw [if_neg (not_lt.mpr hc1.le)] at hbc
    have hval : 2 * (Real.pi : ℂ) * (hh n R y 1 - hh n R y 0) = I * 0 +
        (hh n R y 1 * (((Real.pi : ℝ) : ℂ) - ((-Real.pi : ℝ) : ℂ)) -
          hh n R y 0 * (((Real.pi : ℝ) : ℂ) - ((-Real.pi : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hval]
    exact (hH.const_mul I).add ((((ofR ha2).sub (ofR hac)).const_mul (hh n R y 1)).sub
      (((ofR hb2).sub (ofR hbc)).const_mul (hh n R y 0)))
  have := tendsto_nhds_unique hlim1 hlim2
  linear_combination this

end P246iShift

open P246iShift in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_shift (n : ℕ) (R : ℂ → ℂ) (hR : Differentiable ℂ R) (c : ℝ) (hc0 : -1 < c)
    (hc1 : c < 0) (C A : ℝ) (hA : A < (n : ℝ) + 1)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A) (y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + (n : ℂ) + (t : ℂ) * I) * R (2 + (t : ℂ) * I) /
        ((2 + (t : ℂ) * I - 1) * ∏ j ∈ Finset.range (n + 1), (2 + (t : ℂ) * I + (j : ℂ))) =
      2 * (Real.pi : ℂ) * (R 1 * (y : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) -
          R 0 * (y : ℂ) ^ n / (n.factorial : ℂ)) +
        ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (n : ℂ) + (t : ℂ) * I) * R ((c : ℂ) + (t : ℂ) * I) /
          (((c : ℂ) + (t : ℂ) * I - 1) * ∏ j ∈ Finset.range (n + 1), ((c : ℂ) + (t : ℂ) * I + (j : ℂ))) := by
  have e2 : ∀ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + (n : ℂ) + (t : ℂ) * I) * R (2 + (t : ℂ) * I) /
      ((2 + (t : ℂ) * I - 1) * ∏ j ∈ Finset.range (n + 1), (2 + (t : ℂ) * I + (j : ℂ))) =
      ff n R y (((2 : ℝ) : ℂ) + t * I) := by
    intro t
    simp only [ff, Complex.ofReal_ofNat]
    rw [show (2 : ℂ) + t * I + n = 2 + n + t * I by ring]
  have ec : ∀ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (n : ℂ) + (t : ℂ) * I) * R ((c : ℂ) + (t : ℂ) * I) /
      (((c : ℂ) + (t : ℂ) * I - 1) * ∏ j ∈ Finset.range (n + 1), ((c : ℂ) + (t : ℂ) * I + (j : ℂ))) =
      ff n R y ((c : ℂ) + t * I) := by
    intro t
    simp only [ff]
    rw [show (c : ℂ) + t * I + n = c + n + t * I by ring]
  simp only [e2, ec]
  rw [key n R y hy hR hc0 hc1 hA hgr]
  have h1 : hh n R y 1 = R 1 * (y : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    simp only [hh, Q_one]
    rw [show (1 : ℂ) + n = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    ring
  have h0 : hh n R y 0 = R 0 * (y : ℂ) ^ n / (n.factorial : ℂ) := by
    simp only [hh, Q_zero, zero_add, Complex.cpow_natCast]
    ring
  rw [h1, h0]
