/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `NearCubicPrimality.uniform_character_ramp_count`, Prove2Me theorem bb20b93d-e13d-56e1-891d-b172028fd26b
  https://prove2.me/theorems/bb20b93d-e13d-56e1-891d-b172028fd26b
Submission c1fbad35-ecf2-4d76-863e-23c150ac1063 by Chengu Wang,
  submitted 2026-12-20 07:43 UTC, accepted 2026-12-20 07:47 UTC.
Statement by Chengu Wang, published 2026-12-20 07:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-20 07:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_NearCubicPrimality_uniform_character_ramp_count`;
  49 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_NearCubicPrimality_Parameters
import Definitions.Def_ArtinBV
import Theorems.Thm_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior
import Theorems.Thm_Davenport_norm_LFunction_le_of_re_pos
import Theorems.Thm_DirichletLFunctions_LFunction_center_lower
import Theorems.Thm_LandauCriterion_psi_error_of_riemannHypothesis
import Theorems.Thm_Zeta23_WeilEF_logDeriv_partial_fraction_disk
import Theorems.Thm_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free

/-
Adapted from the verified Prove2Me proof of GRH.grh_implies_psiAP_square_root,
submission d3a1db47-6183-45ac-a447-c305f7dff68a. Its contour and Poisson-kernel
lemmas are retained; the per-scale estimates below preserve additive rather than
multiplicative dependence of the height and modulus logarithms.
-/
set_option autoImplicit false

/-!
# GRH implies `ψ(x; q, a) = x / φ(q) + O(√x log² x)`

Assume `L(s, χ) ≠ 0` for `Re s > 1/2` (all moduli, all Dirichlet characters, except the pole of
the principal character at `s = 1`).  Fix `q ≥ 1` and `a` coprime to `q`.  Then
`|ψ(x; q, a) - x / φ(q)| ≤ C √x log² x` for all `x ≥ 2`.

Outline.

* Since `Λ ≥ 0`, the sharp sum `ψ(x; q, a)` lies between two smoothed sums with the
  trapezoidal weight `w(u) = ((λ/u - 1)⁺ - λ (1/u - 1)⁺) / (λ - 1)`, which is `1` on `(0, 1]`
  and vanishes beyond `λ = 1 + 2^{-J}`, where `x < 2^J ≤ 2x` (`rampP_diffL_bounds`).
* For a nonprincipal character the smoothed sum is a line integral of `L'/L` against the
  kernel `y^s (λ^s - λ) / (s (s - 1))` over `Re s = σ ∈ (1/2, 1)` (a proved platform theorem
  for the ramp sums).  The kernel is dominated by `(λ - 1)` times a sum of `J + 1` Poisson
  kernels at the dyadic scales `1, 2, …, 2^J` (`norm_kapL_le`).
* The integral is bounded without sums over zeros (`rampC_diffL_bound`): on the line,
  `Re L'/L ≥ -C log(q(|t|+4))` because all zeros lie to the left (`re_logDeriv_ge`); writing
  `G = 2 Re G - conj G` (`pos_trick_K`), the part with `Re G` is a sum of Poisson integrals
  `π Re L'/L(σ + 2^j)` (`poisson_scaled`), and the part with `conj G` is an integral of a
  function holomorphic to the right of the line (`reflected_integral_bound_L`).  Each of the
  `J + 1` scales costs `O(J + 1)`, which gives the factor `log² x`.
* The principal character contributes `ψ` at `x(1 + O(1/x))` up to `O(log x log q)`, and
  `ψ(y) = y + O(√y log² y)` under the Riemann hypothesis.  Orthogonality of characters
  (`char_partL`) assembles the estimate.
-/

namespace NearCubicRamp

open Filter Complex ArithmeticFunction MeasureTheory Topology

/-- The generalized Riemann hypothesis in the mission's zero-free form. -/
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

private theorem logDeriv_bound (hGRH : GRHStatement) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (δ : ℝ) (hδ : 0 < δ) (w : ℂ) (hw1 : 1 / 2 + δ ≤ w.re) (hw2 : w.re ≤ 5 / 2) :
    ‖logDeriv (DirichletCharacter.LFunction χ) w‖ ≤
      16 / δ ^ 2 * Real.log (8 * q * (|w.im| + 5)) := by
  set t := w.im with ht
  set c : ℂ := ⟨5 / 2, t⟩ with hc
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hball : ∀ z ∈ Metric.ball c 2, 1 / 2 < z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    have h2 : (z - c).re = z.re - 5 / 2 := by simp [hc]
    rw [h2] at h1
    have h3 := abs_lt.mp (lt_of_le_of_lt h1 hz)
    linarith [h3.1]
  have hne : ∀ z ∈ Metric.ball c 2, DirichletCharacter.LFunction χ z ≠ 0 :=
    fun z hz => hGRH q χ z (hball z hz) (fun h => hχ h.1)
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (Metric.ball c 2) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hcl : (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ c‖ :=
    DirichletLFunctions.LFunction_center_lower χ (by simp only [hc]; norm_num)
  have hM' : 0 < Real.log (8 * q * (|t| + 5)) := by
    apply Real.log_pos
    nlinarith
  have hbound : ∀ z ∈ Metric.ball c 2,
      Real.log ‖DirichletCharacter.LFunction χ z‖ - Real.log ‖DirichletCharacter.LFunction χ c‖ ≤
        Real.log (8 * q * (|t| + 5)) := by
    intro z hz
    have hzre := hball z hz
    have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * q / z.re :=
      Davenport.norm_LFunction_le_of_re_pos q χ hχ z (by linarith)
    have hnz : ‖z‖ ≤ |t| + 5 := by
      have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        simpa using norm_add_le (z - c) c
      have hcn : ‖c‖ ≤ 5 / 2 + |t| := by
        calc ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
          _ = 5 / 2 + |t| := by
            simp only [hc]
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
      have h2 : ‖z - c‖ < 2 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
      linarith
    have h3 : ‖DirichletCharacter.LFunction χ z‖ ≤ 2 * q * (|t| + 5) := by
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * q / z.re := hLz
        _ ≤ (|t| + 5) * q / (1 / 2) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hzre.le
          exact mul_le_mul_of_nonneg_right hnz (by positivity)
        _ = 2 * q * (|t| + 5) := by ring
    have hpos : 0 < ‖DirichletCharacter.LFunction χ z‖ := norm_pos_iff.mpr (hne z hz)
    calc Real.log ‖DirichletCharacter.LFunction χ z‖ -
          Real.log ‖DirichletCharacter.LFunction χ c‖
        ≤ Real.log (2 * q * (|t| + 5)) - Real.log (1 / 4) :=
          sub_le_sub (Real.log_le_log hpos h3) (Real.log_le_log (by norm_num) hcl)
      _ = Real.log (8 * q * (|t| + 5)) := by
          rw [← Real.log_div (by positivity) (by norm_num)]
          congr 1; ring
  have e : w - c = ((w.re - 5 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hc, ht]
  have hρeq : ‖w - c‖ = 5 / 2 - w.re := by
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have hρ : ‖w - c‖ < 2 := by rw [hρeq]; linarith
  have main := ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior hM' hρ hdiff hne hbound
  rw [hρeq] at main
  have h5 : δ ≤ 2 - (5 / 2 - w.re) := by linarith
  have h6 : (0 : ℝ) < 2 - (5 / 2 - w.re) := by linarith
  calc ‖logDeriv (DirichletCharacter.LFunction χ) w‖
      ≤ 4 * Real.log (8 * q * (|t| + 5)) * (2 + (5 / 2 - w.re)) / (2 - (5 / 2 - w.re)) ^ 2 := main
    _ ≤ 4 * Real.log (8 * q * (|t| + 5)) * 4 / δ ^ 2 := by
        apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hδ.le h5 2)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 16 / δ ^ 2 * Real.log (8 * q * (|t| + 5)) := by ring

/-- The bound of `logDeriv_bound`, extended to the whole half-plane `Re w ≥ 1/2 + δ`. -/
private theorem logDeriv_bound_all (hGRH : GRHStatement) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (w : ℂ) (hw1 : 1 / 2 + δ ≤ w.re) :
    ‖logDeriv (DirichletCharacter.LFunction χ) w‖ ≤
      16 / δ ^ 2 * Real.log (8 * q * (‖w‖ + 5)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hn0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hcoef : 0 ≤ 16 / δ ^ 2 := by positivity
  have h8q : (0 : ℝ) ≤ 8 * q := by positivity
  by_cases hw2 : w.re ≤ 5 / 2
  · refine (logDeriv_bound hGRH χ hχ δ hδ w hw1 hw2).trans ?_
    apply mul_le_mul_of_nonneg_left _ hcoef
    apply Real.log_le_log
    · have := abs_nonneg w.im
      positivity
    · have h := Complex.abs_im_le_norm w
      nlinarith
  · have hw2' : 5 / 2 < w.re := not_le.mp hw2
    have hball : ∀ z ∈ Metric.ball w 2, 1 / 2 < z.re := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 : |(z - w).re| ≤ ‖z - w‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re] at h1
      have h3 := abs_lt.mp (lt_of_le_of_lt h1 hz)
      linarith [h3.1]
    have hne : ∀ z ∈ Metric.ball w 2, DirichletCharacter.LFunction χ z ≠ 0 :=
      fun z hz => hGRH q χ z (hball z hz) (fun h => hχ h.1)
    have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (Metric.ball w 2) :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    have hcl : (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ w‖ :=
      DirichletLFunctions.LFunction_center_lower χ (by linarith)
    have hM' : 0 < Real.log (8 * q * (‖w‖ + 2)) := by
      apply Real.log_pos
      nlinarith
    have hbound : ∀ z ∈ Metric.ball w 2,
        Real.log ‖DirichletCharacter.LFunction χ z‖ -
          Real.log ‖DirichletCharacter.LFunction χ w‖ ≤ Real.log (8 * q * (‖w‖ + 2)) := by
      intro z hz
      have hzre := hball z hz
      have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * q / z.re :=
        Davenport.norm_LFunction_le_of_re_pos q χ hχ z (by linarith)
      have hnz : ‖z‖ ≤ ‖w‖ + 2 := by
        have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
        have h2 : ‖z - w‖ < 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
        linarith
      have h3 : ‖DirichletCharacter.LFunction χ z‖ ≤ 2 * q * (‖w‖ + 2) := by
        calc ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * q / z.re := hLz
          _ ≤ (‖w‖ + 2) * q / (1 / 2) := by
            apply div_le_div₀ (by positivity) _ (by norm_num) hzre.le
            exact mul_le_mul_of_nonneg_right hnz (by positivity)
          _ = 2 * q * (‖w‖ + 2) := by ring
      have hpos : 0 < ‖DirichletCharacter.LFunction χ z‖ := norm_pos_iff.mpr (hne z hz)
      calc Real.log ‖DirichletCharacter.LFunction χ z‖ -
            Real.log ‖DirichletCharacter.LFunction χ w‖
          ≤ Real.log (2 * q * (‖w‖ + 2)) - Real.log (1 / 4) :=
            sub_le_sub (Real.log_le_log hpos h3) (Real.log_le_log (by norm_num) hcl)
        _ = Real.log (8 * q * (‖w‖ + 2)) := by
            rw [← Real.log_div (by positivity) (by norm_num)]
            congr 1; ring
    have hρ : ‖w - w‖ < 2 := by simp
    have main := ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior hM' hρ hdiff hne hbound
    rw [sub_self, norm_zero] at main
    have hmono : Real.log (8 * q * (‖w‖ + 2)) ≤ Real.log (8 * q * (‖w‖ + 5)) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have h16 : (16 : ℝ) ≤ 16 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hL5 : 0 ≤ Real.log (8 * q * (‖w‖ + 5)) := le_trans hM'.le hmono
    calc ‖logDeriv (DirichletCharacter.LFunction χ) w‖
        ≤ 4 * Real.log (8 * q * (‖w‖ + 2)) * (2 + 0) / (2 - 0) ^ 2 := main
      _ = 2 * Real.log (8 * q * (‖w‖ + 2)) := by ring
      _ ≤ 16 * Real.log (8 * q * (‖w‖ + 5)) := by nlinarith
      _ ≤ 16 / δ ^ 2 * Real.log (8 * q * (‖w‖ + 5)) := mul_le_mul_of_nonneg_right h16 hL5

private theorem logDeriv_differentiableOn (hGRH : GRHStatement) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (logDeriv (DirichletCharacter.LFunction χ)) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := hs
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hne : DirichletCharacter.LFunction χ s ≠ 0 := hGRH q χ s hs' (fun h => hχ h.1)
  have e : logDeriv (DirichletCharacter.LFunction χ) = fun z : ℂ =>
      deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z := by
    funext z; rfl
  rw [e]
  exact ((hL.deriv.differentiableAt).div hL.differentiableAt hne).differentiableWithinAt

/-! ### Points on a vertical line -/

private theorem re_line (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp

private theorem im_line (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

private theorem abs_im_le_norm_line (x y : ℝ) : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
  have h := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
  rwa [im_line] at h

private theorem abs_re_le_norm_line (x y : ℝ) : |x| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
  have h := Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
  rwa [re_line] at h

/-! ### Moving a vertical line integral to `+∞` -/

/-- If `Φ` is holomorphic on the closed half-plane `Re s ≥ σ` and `O(|s|^{-3/2})` at infinity
there, then its integral over the line `Re s = σ` vanishes. -/
private theorem integral_vertical_eq_zero {Φ : ℂ → ℂ} {σ R₀ B : ℝ} (hσ : 0 ≤ σ) (hB0 : 0 ≤ B)
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | σ ≤ s.re})
    (hB : ∀ s : ℂ, σ ≤ s.re → R₀ ≤ ‖s‖ → ‖Φ s‖ ≤ B * (1 + ‖s‖) ^ (-(3 / 2 : ℝ))) :
    Integrable (fun t : ℝ => Φ ((σ : ℂ) + (t : ℂ) * I)) ∧
      ∫ t : ℝ, Φ ((σ : ℂ) + (t : ℂ) * I) = 0 := by
  have hcont : Continuous (fun t : ℝ => Φ ((σ : ℂ) + (t : ℂ) * I)) := by
    apply hΦ.continuousOn.comp_continuous (by fun_prop)
    intro t
    show σ ≤ ((σ : ℂ) + (t : ℂ) * I).re
    rw [re_line]
  -- integrability
  have hint : Integrable (fun t : ℝ => Φ ((σ : ℂ) + (t : ℂ) * I)) := by
    obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = max R₀ 0 := ⟨_, rfl⟩
    have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; exact le_max_right _ _
    have hR₁R : R₀ ≤ R₁ := by rw [hR₁]; exact le_max_left _ _
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := -R₁) (b := R₁)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hdom : Integrable (fun t : ℝ =>
        (B + |C₁| * (1 + R₁) ^ (3 / 2 : ℝ)) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      (integrable_one_add_norm (E := ℝ) (r := 3 / 2)
        (by rw [Module.finrank_self]; norm_num)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hbr : 0 < (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hK : 0 ≤ |C₁| * (1 + R₁) ^ (3 / 2 : ℝ) := by positivity
    by_cases ht : |t| ≤ R₁
    · have h1 : ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C₁ :=
        hC₁ t (by rw [Set.mem_Icc]; exact abs_le.mp ht)
      have h3 : (1 + ‖t‖) ^ (3 / 2 : ℝ) ≤ (1 + R₁) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by rw [Real.norm_eq_abs]; linarith) (by norm_num)
      have h2 : (1 : ℝ) ≤ (1 + R₁) ^ (3 / 2 : ℝ) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
        linarith
      calc ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ |C₁| := h1.trans (le_abs_self _)
        _ ≤ |C₁| * ((1 + R₁) ^ (3 / 2 : ℝ) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) := by
            nlinarith [abs_nonneg C₁]
        _ ≤ (B + |C₁| * (1 + R₁) ^ (3 / 2 : ℝ)) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
            nlinarith [mul_nonneg hB0 hbr.le]
    · have ht' : R₁ < |t| := not_le.mp ht
      have hs := abs_im_le_norm_line σ t
      have h1 := hB ((σ : ℂ) + (t : ℂ) * I) (by rw [re_line]) (by linarith)
      have h2 : (1 + ‖(σ : ℂ) + (t : ℂ) * I‖) ^ (-(3 / 2 : ℝ)) ≤ (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [Real.norm_eq_abs]; linarith)
          (by norm_num)
      calc ‖Φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B * (1 + ‖(σ : ℂ) + (t : ℂ) * I‖) ^ (-(3 / 2 : ℝ)) := h1
        _ ≤ B * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hB0
        _ ≤ (B + |C₁| * (1 + R₁) ^ (3 / 2 : ℝ)) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
            nlinarith
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * I)) atTop
      (𝓝 (∫ t : ℝ, Φ ((σ : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hzero : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Φ ((σ : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
    have hb : Tendsto (fun T : ℝ => 4 * B * T ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul (4 * B)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (max R₀ 1)] with T hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hTR : R₀ ≤ T := le_trans (le_max_left _ _) hT
    have hT0 : 0 < T := by linarith
    have hrect : (∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((T : ℝ) : ℂ) * I)) +
        I • (∫ y : ℝ in (-T)..T, Φ (((σ + T : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-T)..T, Φ ((σ : ℂ) + (y : ℂ) * I)) = 0 :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
        (⟨σ, -T⟩ : ℂ) (⟨σ + T, T⟩ : ℂ)
        (hΦ.mono (by
          intro s hs
          rw [Complex.mem_reProdIm] at hs
          have h := hs.1
          rw [Set.uIcc_of_le (by simp only []; linarith)] at h
          exact h.1))
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = B * T ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
    have hedge : ∀ s : ℂ, σ ≤ s.re → T ≤ ‖s‖ → ‖Φ s‖ ≤ c := by
      intro s hs1 hs2
      rw [hc]
      refine (hB s hs1 (hTR.trans hs2)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB0
      exact Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by norm_num)
    have h1 : ‖∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ c * |σ + T - σ| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      apply hedge
      · rw [re_line]; exact hx.1.le
      · have h := abs_im_le_norm_line x (-T)
        rwa [abs_neg, abs_of_pos hT0] at h
    have h2 : ‖∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((T : ℝ) : ℂ) * I)‖ ≤ c * |σ + T - σ| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      apply hedge
      · rw [re_line]; exact hx.1.le
      · have h := abs_im_le_norm_line x T
        rwa [abs_of_pos hT0] at h
    have h3 : ‖∫ y : ℝ in (-T)..T, Φ (((σ + T : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ c * |T - -T| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      apply hedge
      · rw [re_line]; linarith
      · have h := abs_re_le_norm_line (σ + T) y
        rw [abs_of_pos (by linarith)] at h
        linarith
    have e1 : |σ + T - σ| = T := by rw [add_sub_cancel_left, abs_of_pos hT0]
    have e2 : |T - -T| = 2 * T := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [e1] at h1 h2
    rw [e2] at h3
    have hmain : I • (∫ y : ℝ in (-T)..T, Φ ((σ : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((T : ℝ) : ℂ) * I)) +
        I • (∫ y : ℝ in (-T)..T, Φ (((σ + T : ℝ) : ℂ) + (y : ℂ) * I)) :=
      (sub_eq_zero.mp hrect).symm
    have hnorm : ‖∫ y : ℝ in (-T)..T, Φ ((σ : ℂ) + (y : ℂ) * I)‖ =
        ‖I • (∫ y : ℝ in (-T)..T, Φ ((σ : ℂ) + (y : ℂ) * I))‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    have hcT : c * T = B * T ^ (-(1 / 2 : ℝ)) := by
      rw [hc, show (-(1 / 2 : ℝ)) = -(3 / 2) + 1 by norm_num, Real.rpow_add hT0, Real.rpow_one]
      ring
    rw [hnorm, hmain]
    calc ‖(∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((T : ℝ) : ℂ) * I)) +
          I • (∫ y : ℝ in (-T)..T, Φ (((σ + T : ℝ) : ℂ) + (y : ℂ) * I))‖
        ≤ ‖∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((T : ℝ) : ℂ) * I)‖ +
          ‖I • (∫ y : ℝ in (-T)..T, Φ (((σ + T : ℝ) : ℂ) + (y : ℂ) * I))‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ = ‖∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ x : ℝ in σ..(σ + T), Φ ((x : ℂ) + ((T : ℝ) : ℂ) * I)‖ +
          ‖∫ y : ℝ in (-T)..T, Φ (((σ + T : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ 4 * (c * T) := by linarith
      _ = 4 * B * T ^ (-(1 / 2 : ℝ)) := by rw [hcT]; ring
  exact tendsto_nhds_unique hlim hzero

/-! ### A one-sided bound for `L'/L` to the right of the critical line -/

/-- Under GRH the real part of `L'/L(s, χ)` is bounded below by `-C log(q(|t|+4))` on
`1/2 < Re s ≤ 2`: the zeros lie to the left, so each term `1/(s-ρ)` has positive real part. -/
private theorem re_logDeriv_ge (hGRH : GRHStatement) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    -(22397500 * Real.log (50 * q * (|t| + 4))) ≤
      (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * I)).re := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  have ht0 : 0 ≤ |t| := abs_nonneg t
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀ = ((2 : ℝ) : ℂ) + (t : ℂ) * I := ⟨_, rfl⟩
  have hs₀re : s₀.re = 2 := by rw [hs₀, re_line]
  have hs₀im : s₀.im = t := by rw [hs₀, im_line]
  have hdiffL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hfa : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall s₀ 2) :=
    fun z _ => hdiffL.analyticAt z
  have hcl : (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ s₀‖ :=
    DirichletLFunctions.LFunction_center_lower χ (by rw [hs₀re])
  have hf0 : DirichletCharacter.LFunction χ s₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hcl; norm_num at hcl
  have hB2 : (2 : ℝ) ≤ 50 * q * (|t| + 4) := by nlinarith
  have hB0 : (0 : ℝ) ≤ 50 * q * (|t| + 4) := by linarith
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24 / 25 * 2),
      ‖DirichletCharacter.LFunction χ w‖ ≤
        50 * q * (|t| + 4) * ‖DirichletCharacter.LFunction χ s₀‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, hs₀re] at h1
    have h3 := abs_le.mp (h1.trans hw)
    have hwre : 2 / 25 ≤ w.re := by linarith [h3.1]
    have hLw : ‖DirichletCharacter.LFunction χ w‖ ≤ ‖w‖ * q / w.re :=
      Davenport.norm_LFunction_le_of_re_pos q χ hχ w (by linarith)
    have hs₀n : ‖s₀‖ ≤ 2 + |t| := by
      calc ‖s₀‖ ≤ |s₀.re| + |s₀.im| := Complex.norm_le_abs_re_add_abs_im s₀
        _ = 2 + |t| := by rw [hs₀re, hs₀im]; norm_num
    have hnw : ‖w‖ ≤ |t| + 4 := by
      have h4 : ‖w‖ ≤ ‖w - s₀‖ + ‖s₀‖ := by simpa using norm_add_le (w - s₀) s₀
      linarith
    have h5 : ‖DirichletCharacter.LFunction χ w‖ ≤ 25 / 2 * q * (|t| + 4) := by
      calc ‖DirichletCharacter.LFunction χ w‖ ≤ ‖w‖ * q / w.re := hLw
        _ ≤ (|t| + 4) * q / (2 / 25) := by
          apply div_le_div₀ (by positivity) _ (by norm_num) hwre
          exact mul_le_mul_of_nonneg_right hnw (by positivity)
        _ = 25 / 2 * q * (|t| + 4) := by ring
    nlinarith
  obtain ⟨Z, hZ, -, hpf⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk
    (by norm_num : (0 : ℝ) < 2) hfa hf0 hB2 hfB
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (t : ℂ) * I := ⟨_, rfl⟩
  rw [← hs]
  have hsre : s.re = σ := by rw [hs, re_line]
  have hsmem : s ∈ Metric.closedBall s₀ (83 / 100 * 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : s - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hs, hs₀]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hsne : DirichletCharacter.LFunction χ s ≠ 0 :=
    hGRH q χ s (by rw [hsre]; exact hσ) (fun h => hχ h.1)
  have hmain := hpf s hsmem hsne
  have hsum : 0 ≤ (∑ ρ ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ => ?_
    have hρ' : ρ ∈ {ρ ∈ Metric.closedBall s₀ (22 / 25 * 2) |
        DirichletCharacter.LFunction χ ρ = 0} := by
      rw [← hZ]; exact Finset.mem_coe.mpr hρ
    have hρ0 : DirichletCharacter.LFunction χ ρ = 0 := hρ'.2
    have hρre : ρ.re ≤ 1 / 2 := by
      by_contra h
      exact hGRH q χ ρ (not_le.mp h) (fun h' => hχ h'.1) hρ0
    rw [Complex.div_re, Complex.natCast_im, Complex.natCast_re, zero_mul, zero_div, add_zero]
    apply div_nonneg
    · apply mul_nonneg (Nat.cast_nonneg _)
      rw [Complex.sub_re, hsre]; linarith
    · exact Complex.normSq_nonneg _
  have h := Complex.abs_re_le_norm (logDeriv (DirichletCharacter.LFunction χ) s -
    ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
  rw [Complex.sub_re] at h
  have h' := (abs_le.mp h).1
  have e : (44795000 : ℝ) / 2 * Real.log (50 * q * (|t| + 4)) =
      22397500 * Real.log (50 * q * (|t| + 4)) := by ring
  linarith

/-! ### Elementary helpers -/

private theorem norm_two_c : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

private theorem log_mul_le {k q : ℝ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Real.log (k * q) ≤ k * (1 + Real.log q) := by
  have h1 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : 0 ≤ Real.log q := Real.log_nonneg hq
  rw [Real.log_mul (by linarith) (by linarith)]
  nlinarith

private theorem cpow_eq_exp {y : ℝ} (hy : 0 < y) (z : ℂ) :
    (y : ℂ) ^ z = cexp (z * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le, mul_comm]

private theorem norm_exp_I_mul (t L : ℝ) : ‖cexp ((t : ℂ) * I * (L : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have h : ((t : ℂ) * I * (L : ℂ)).re = 0 := by simp
  rw [h, Real.exp_zero]

private theorem norm_exp_neg_I_mul (t L : ℝ) : ‖cexp (-((t : ℂ) * I) * (L : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have h : (-((t : ℂ) * I) * (L : ℂ)).re = 0 := by simp
  rw [h, Real.exp_zero]

private theorem integrable_log_div :
    Integrable (fun t : ℝ => Real.log (|t| + 4) * (1 + t ^ 2)⁻¹) := by
  have hc : Continuous (fun t : ℝ => Real.log (|t| + 4) * (1 + t ^ 2)⁻¹) := by
    apply Continuous.mul
    · exact Continuous.log (by fun_prop) (fun t => by positivity)
    · exact Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  have hdom : Integrable (fun t : ℝ => 8 * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 3 / 2)
      (by rw [Module.finrank_self]; norm_num)).const_mul 8
  refine hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hu : 0 < 1 + |t| := by positivity
  have hlog0 : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith)
  have hP : 0 < (1 + t ^ 2)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog0 hP.le), Real.norm_eq_abs]
  have h1 : Real.log (|t| + 4) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h := log_le_two_sqrt (x := |t| + 4) (by linarith)
    have h2 : Real.sqrt (|t| + 4) ≤ 2 * Real.sqrt (1 + |t|) := by
      have h3 : Real.sqrt (|t| + 4) ≤ Real.sqrt (4 * (1 + |t|)) :=
        Real.sqrt_le_sqrt (by linarith)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), h4] at h3
      exact h3
    rw [← Real.sqrt_eq_rpow]
    linarith
  have h2 : (1 + t ^ 2)⁻¹ ≤ 2 * (1 + |t|) ^ (-2 : ℝ) := by
    have h3 : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hu.le, Real.rpow_two]
    rw [h3, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have e : (1 + |t|) ^ (-(3 / 2 : ℝ)) = (1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  have hr1 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu.le _
  calc Real.log (|t| + 4) * (1 + t ^ 2)⁻¹
      ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) * (2 * (1 + |t|) ^ (-2 : ℝ)) :=
        mul_le_mul h1 h2 hP.le (by positivity)
    _ = 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [e]; ring

private theorem integrable_cpow_mul {F : ℝ → ℂ} (hF : Integrable F) {y σ : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t) := by
  have e : (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ => cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)) := by
    funext t; exact cpow_eq_exp hy _
  have hc : Continuous (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
    rw [e]; fun_prop
  refine hF.bdd_mul (c := Real.exp (σ * Real.log y)) hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [cpow_eq_exp hy, Complex.norm_exp]
  have h : (((σ : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)).re = σ * Real.log y := by simp
  rw [h]

/-! ### Subtracting the value at a point to the right of the line -/

/-- If `H` and `V` are holomorphic on `Re s ≥ σ`, with `H = O(|s|^{1/2})` and `V = O(1/|s|)`,
and `Re a > σ`, then `∫ (H(s) - H(a)) V(s)/(s - a)` over the line `Re s = σ` vanishes. -/
private theorem integral_sub_const_mul_kernel {H V : ℂ → ℂ} {σ B D : ℝ} {a : ℂ} (hσ : 0 ≤ σ)
    (ha : σ < a.re) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hH : DifferentiableOn ℂ H {s : ℂ | σ ≤ s.re})
    (hV : DifferentiableOn ℂ V {s : ℂ | σ ≤ s.re})
    (hHg : ∀ s : ℂ, σ ≤ s.re → ‖H s‖ ≤ B * (1 + ‖s‖) ^ (1 / 2 : ℝ))
    (hVg : ∀ s : ℂ, σ ≤ s.re → ‖V s‖ ≤ D * (1 + ‖s‖) ^ (-1 : ℝ)) :
    Integrable (fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) *
        (V ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I - a))) ∧
      ∫ t : ℝ, (H ((σ : ℂ) + (t : ℂ) * I) - H a) *
        (V ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I - a)) = 0 := by
  have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hnhds : {s : ℂ | σ ≤ s.re} ∈ 𝓝 a :=
    Filter.mem_of_superset (hopen.mem_nhds ha)
      (fun s (hs : σ < s.re) => (le_of_lt hs : σ ≤ s.re))
  have hΦ : DifferentiableOn ℂ (fun s => dslope H a s * V s) {s : ℂ | σ ≤ s.re} :=
    ((Complex.differentiableOn_dslope hnhds).mpr hH).mul hV
  have hdecay : ∀ s : ℂ, σ ≤ s.re → 2 * ‖a‖ + 1 ≤ ‖s‖ →
      ‖dslope H a s * V s‖ ≤ 8 * B * D * (1 + ‖s‖) ^ (-(3 / 2 : ℝ)) := by
    intro s hs1 hs2
    have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
    have hu : 0 < 1 + ‖s‖ := by positivity
    have hne : s ≠ a := by
      intro h; rw [h] at hs2; linarith
    have hsa : (1 + ‖s‖) / 4 ≤ ‖s - a‖ := by
      have := norm_sub_norm_le s a
      linarith
    have hsa0 : 0 < ‖s - a‖ := by linarith
    have hr1 : 0 ≤ (1 + ‖s‖) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu.le _
    have hr2 : 0 ≤ (1 + ‖s‖) ^ (-1 : ℝ) := Real.rpow_nonneg hu.le _
    have h1 : ‖H s - H a‖ ≤ 2 * B * (1 + ‖s‖) ^ (1 / 2 : ℝ) := by
      have h2 : (1 + ‖a‖) ^ (1 / 2 : ℝ) ≤ (1 + ‖s‖) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h3 := hHg a ha.le
      have h4 := hHg s hs1
      calc ‖H s - H a‖ ≤ ‖H s‖ + ‖H a‖ := norm_sub_le _ _
        _ ≤ B * (1 + ‖s‖) ^ (1 / 2 : ℝ) + B * (1 + ‖a‖) ^ (1 / 2 : ℝ) := add_le_add h4 h3
        _ ≤ 2 * B * (1 + ‖s‖) ^ (1 / 2 : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left h2 hB0]
    have h5 := hVg s hs1
    have h7 : ‖s - a‖⁻¹ ≤ 4 * (1 + ‖s‖) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      have := inv_anti₀ (by positivity : (0 : ℝ) < (1 + ‖s‖) / 4) hsa
      rwa [inv_div, div_eq_mul_inv] at this
    have e : (1 + ‖s‖) ^ (-(3 / 2 : ℝ)) =
        (1 + ‖s‖) ^ (1 / 2 : ℝ) * (1 + ‖s‖) ^ (-1 : ℝ) * (1 + ‖s‖) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]; norm_num
    rw [dslope_of_ne _ hne, slope_def_field, norm_mul, norm_div, div_eq_mul_inv]
    calc ‖H s - H a‖ * ‖s - a‖⁻¹ * ‖V s‖
        ≤ 2 * B * (1 + ‖s‖) ^ (1 / 2 : ℝ) * (4 * (1 + ‖s‖) ^ (-1 : ℝ)) *
            (D * (1 + ‖s‖) ^ (-1 : ℝ)) :=
          mul_le_mul (mul_le_mul h1 h7 (by positivity) (by positivity)) h5 (norm_nonneg _)
            (by positivity)
      _ = 8 * B * D * (1 + ‖s‖) ^ (-(3 / 2 : ℝ)) := by rw [e]; ring
  have res := integral_vertical_eq_zero (R₀ := 2 * ‖a‖ + 1) hσ
    (by positivity : (0 : ℝ) ≤ 8 * B * D) hΦ hdecay
  have key : (fun t : ℝ => dslope H a ((σ : ℂ) + (t : ℂ) * I) * V ((σ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) *
        (V ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I - a)) := by
    funext t
    have hne : (σ : ℂ) + (t : ℂ) * I ≠ a := by
      intro h
      have h' := congrArg Complex.re h
      rw [re_line] at h'
      linarith
    rw [dslope_of_ne _ hne, slope_def_field]
    ring
  rw [key] at res
  exact res

/-! ### The Poisson integral on a vertical line -/

private theorem poisson_identity {H : ℂ → ℂ} {σ B : ℝ} (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hB0 : 0 ≤ B)
    (hH : DifferentiableOn ℂ H {s : ℂ | σ ≤ s.re})
    (hHg : ∀ s : ℂ, σ ≤ s.re → ‖H s‖ ≤ B * (1 + ‖s‖) ^ (1 / 2 : ℝ)) :
    Integrable (fun t : ℝ => H ((σ : ℂ) + (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ)) ∧
      ∫ t : ℝ, H ((σ : ℂ) + (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * H ((σ + 1 : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((σ - 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((σ + 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← ha]
  have hare : a.re = σ + 1 := by rw [ha, Complex.ofReal_re]
  have hcn : ‖c‖ ≤ 1 := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hlow : ∀ s : ℂ, σ ≤ s.re → (1 + ‖s‖) / 4 ≤ ‖s - c‖ := by
    intro s hs
    have h1 : 1 ≤ ‖s - c‖ := by
      have h := Complex.abs_re_le_norm (s - c)
      have hcre : c.re = σ - 1 := by rw [hc, Complex.ofReal_re]
      rw [Complex.sub_re, hcre] at h
      have h' := (abs_le.mp h).2
      linarith
    have h2 := norm_sub_norm_le s c
    linarith
  have hV : DifferentiableOn ℂ (fun s : ℂ => (s - c)⁻¹) {s : ℂ | σ ≤ s.re} := by
    intro s hs
    have hne : s - c ≠ 0 := by
      intro h
      have h1 := hlow s hs
      rw [h, norm_zero] at h1
      have h2 : 0 ≤ ‖s‖ := norm_nonneg s
      linarith
    exact ((differentiableAt_id.sub_const c).inv hne).differentiableWithinAt
  have hVg : ∀ s : ℂ, σ ≤ s.re → ‖(s - c)⁻¹‖ ≤ 4 * (1 + ‖s‖) ^ (-1 : ℝ) := by
    intro s hs
    have h := hlow s hs
    rw [norm_inv, Real.rpow_neg_one]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 + ‖s‖) / 4) h
    rwa [inv_div, div_eq_mul_inv] at h1
  obtain ⟨hint, hzero⟩ := integral_sub_const_mul_kernel (a := a) hσ (by rw [hare]; linarith)
    hB0 (by norm_num : (0 : ℝ) ≤ 4) hH hV hHg hVg
  have key : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I - c)⁻¹ / ((σ : ℂ) + (t : ℂ) * I - a) =
      -(((1 + t ^ 2 : ℝ) : ℂ))⁻¹ := by
    intro t
    have h1 : (1 + (t : ℂ) * I) * (1 - (t : ℂ) * I) = ((1 + t ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(t : ℂ) ^ 2) * Complex.I_sq
    have e1 : (σ : ℂ) + (t : ℂ) * I - c = 1 + (t : ℂ) * I := by rw [hc]; push_cast; ring
    have e2 : (σ : ℂ) + (t : ℂ) * I - a = -(1 - (t : ℂ) * I) := by rw [ha]; push_cast; ring
    rw [e1, e2, ← h1, div_neg, div_eq_mul_inv, mul_inv]
  have hfun : (fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) *
        (((σ : ℂ) + (t : ℂ) * I - c)⁻¹ / ((σ : ℂ) + (t : ℂ) * I - a))) =
      fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) * (-(((1 + t ^ 2 : ℝ) : ℂ))⁻¹) := by
    funext t; rw [key]
  rw [hfun] at hint hzero
  have hP : Integrable (fun t : ℝ => (((1 + t ^ 2 : ℝ) : ℂ))⁻¹) := by
    have h := Complex.ofRealCLM.integrable_comp integrable_inv_one_add_sq
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [Complex.ofRealCLM_apply]
    exact Complex.ofReal_inv _
  have hPint : ∫ t : ℝ, (((1 + t ^ 2 : ℝ) : ℂ))⁻¹ = (Real.pi : ℂ) := by
    have h := Complex.ofRealCLM.integral_comp_comm integrable_inv_one_add_sq
    rw [integral_univ_inv_one_add_sq, Complex.ofRealCLM_apply] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Complex.ofRealCLM_apply]
    exact (Complex.ofReal_inv _).symm
  have hsplit : (fun t : ℝ => H ((σ : ℂ) + (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ)) =
      fun t : ℝ => H a * (((1 + t ^ 2 : ℝ) : ℂ))⁻¹ -
        (H ((σ : ℂ) + (t : ℂ) * I) - H a) * (-(((1 + t ^ 2 : ℝ) : ℂ))⁻¹) := by
    funext t; rw [div_eq_mul_inv]; ring
  rw [hsplit]
  refine ⟨(hP.const_mul (H a)).sub hint, ?_⟩
  rw [integral_sub (hP.const_mul (H a)) hint, hzero, sub_zero, integral_const_mul, hPint,
    mul_comm]

/-- The ramp sum `∑_{n ≤ y} Λ(n) χ(n) (y/n - 1)` of a Dirichlet character. -/
private noncomputable def rampC {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊y⌋₊ + 1),
    (Λ n : ℂ) * χ (n : ZMod q) * ((max (y / (n : ℝ) - 1) 0 : ℝ) : ℂ)

/-- The ramp sum `∑_{n ≤ y, P n} Λ(n) (y/n - 1)`. -/
private noncomputable def rampP (P : ℕ → Prop) [DecidablePred P] (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (⌊y⌋₊ + 1)).filter P, Λ n * max (y / (n : ℝ) - 1) 0

private theorem rampP_eq_sum_range (P : ℕ → Prop) [DecidablePred P] {y : ℝ} (hy : 0 ≤ y) {N : ℕ}
    (hN : ⌊y⌋₊ ≤ N) :
    rampP P y = ∑ n ∈ (Finset.range (N + 1)).filter P, Λ n * max (y / (n : ℝ) - 1) 0 := by
  unfold rampP
  apply Finset.sum_subset
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro n hn hn'
    rw [Finset.mem_filter] at hn hn'
    have hlt : ⌊y⌋₊ < n := by
      by_contra h
      exact hn' ⟨Finset.mem_range.mpr (by omega), hn.2⟩
    have hyn : y < n := Nat.lt_of_floor_lt hlt
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt hy hyn
    have h1 : y / (n : ℝ) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hn0]; exact hyn.le
    rw [max_eq_right h1, mul_zero]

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

private theorem rampC_one (q : ℕ) [NeZero q] (y : ℝ) :
    rampC (1 : DirichletCharacter ℂ q) y = ((rampP (fun n => n.Coprime q) y : ℝ) : ℂ) := by
  unfold rampC rampP
  rw [Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : n.Coprime q
  · rw [if_pos h, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h), mul_one,
      Complex.ofReal_mul]
  · rw [if_neg h, MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu)),
      mul_zero, zero_mul, Complex.ofReal_zero]

private theorem ramp_orthogonality (q a : ℕ) [NeZero q] (ha : a.Coprime q) (y : ℝ) :
    ((q.totient : ℝ) : ℂ) * ((rampP (fun n => n ≡ a [MOD q]) y : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * rampC χ y := by
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hR : ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * rampC χ y =
      ∑ n ∈ Finset.range (⌊y⌋₊ + 1), ((Λ n * max (y / (n : ℝ) - 1) 0 : ℝ) : ℂ) *
        (if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
    unfold rampC
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (n : ZMod q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.ofReal_mul]
    ring
  rw [hR]
  unfold rampP
  rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : n ≡ a [MOD q]
  · have h' : (a : ZMod q) = (n : ZMod q) := (ZMod.natCast_eq_natCast_iff a n q).mpr h.symm
    rw [if_pos h, if_pos h', Complex.ofReal_natCast]
    ring
  · have h' : ¬ (a : ZMod q) = (n : ZMod q) :=
      fun e => h ((ZMod.natCast_eq_natCast_iff a n q).mp e).symm
    rw [if_neg h, if_neg h', Complex.ofReal_zero, mul_zero, mul_zero]

/-! ### The positivity argument with a general majorant -/

/-- If `Re G ≥ -ℓ` on the line and `|m| ≤ K`, the integral of `G` against `m` is controlled by
the integrals of `Re G` and `ℓ` against `K` and by the integral of `G` against `conj m`. -/
private theorem pos_trick_K {G m : ℝ → ℂ} {ℓ K : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ (G t).re + ℓ t) (hℓ : ∀ t, 0 ≤ ℓ t)
    (hm : ∀ t, ‖m t‖ ≤ K t)
    (hGm : Integrable (fun t => G t * m t))
    (hGc : Integrable (fun t => G t * (starRingEnd ℂ) (m t)))
    (hGK : Integrable (fun t : ℝ => (G t).re * K t))
    (hℓK : Integrable (fun t : ℝ => ℓ t * K t)) :
    ‖∫ t, G t * m t‖ ≤
      2 * ((∫ t : ℝ, (G t).re * K t) + 2 * ∫ t : ℝ, ℓ t * K t) +
        ‖∫ t, G t * (starRingEnd ℂ) (m t)‖ := by
  have hcm : Integrable (fun t => (starRingEnd ℂ) (G t) * m t) := by
    have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp hGc
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp
  have hsplit : ∀ t, G t * m t =
      2 * (((G t).re : ℂ) * m t) - (starRingEnd ℂ) (G t) * m t := by
    intro t
    have h := Complex.add_conj (G t)
    have h' : (starRingEnd ℂ) (G t) = ((2 * (G t).re : ℝ) : ℂ) - G t := by rw [← h]; ring
    rw [h']; push_cast; ring
  have hRe : Integrable (fun t => ((G t).re : ℂ) * m t) := by
    have h := (hGm.add hcm).const_mul (1 / 2 : ℂ)
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [hsplit t]; ring
  have h1 : ∫ t, G t * m t =
      2 * (∫ t, ((G t).re : ℂ) * m t) - ∫ t, (starRingEnd ℂ) (G t) * m t := by
    rw [← integral_const_mul, ← integral_sub (hRe.const_mul 2) hcm]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  have h2 : ‖∫ t, (starRingEnd ℂ) (G t) * m t‖ = ‖∫ t, G t * (starRingEnd ℂ) (m t)‖ := by
    have e : (fun t => (starRingEnd ℂ) (G t) * m t) =
        fun t => (starRingEnd ℂ) (G t * (starRingEnd ℂ) (m t)) := by
      funext t; simp
    rw [e, integral_conj, Complex.norm_conj]
  have h3 : ‖∫ t, ((G t).re : ℂ) * m t‖ ≤
      (∫ t : ℝ, (G t).re * K t) + 2 * ∫ t : ℝ, ℓ t * K t := by
    have hdom : Integrable (fun t : ℝ => (G t).re * K t + 2 * (ℓ t * K t)) :=
      hGK.add (hℓK.const_mul 2)
    calc ‖∫ t, ((G t).re : ℂ) * m t‖
        ≤ ∫ t : ℝ, ((G t).re * K t + 2 * (ℓ t * K t)) := by
          apply norm_integral_le_of_norm_le hdom
          refine Eventually.of_forall fun t => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have habs : |(G t).re| ≤ (G t).re + 2 * ℓ t := by
            rw [abs_le]; constructor <;> linarith [hpos t, hℓ t]
          calc |(G t).re| * ‖m t‖ ≤ ((G t).re + 2 * ℓ t) * K t :=
                mul_le_mul habs (hm t) (norm_nonneg _) (by linarith [hpos t, hℓ t])
            _ = (G t).re * K t + 2 * (ℓ t * K t) := by ring
      _ = (∫ t : ℝ, (G t).re * K t) + 2 * ∫ t : ℝ, ℓ t * K t := by
          rw [integral_add hGK (hℓK.const_mul 2), integral_const_mul]
  rw [h1]
  calc ‖2 * (∫ t, ((G t).re : ℂ) * m t) - ∫ t, (starRingEnd ℂ) (G t) * m t‖
      ≤ ‖2 * (∫ t, ((G t).re : ℂ) * m t)‖ + ‖∫ t, (starRingEnd ℂ) (G t) * m t‖ :=
        norm_sub_le _ _
    _ = 2 * ‖∫ t, ((G t).re : ℂ) * m t‖ + ‖∫ t, G t * (starRingEnd ℂ) (m t)‖ := by
        rw [norm_mul, h2, norm_two_c]
    _ ≤ 2 * ((∫ t : ℝ, (G t).re * K t) + 2 * ∫ t : ℝ, ℓ t * K t) +
          ‖∫ t, G t * (starRingEnd ℂ) (m t)‖ := by linarith

/-! ### Poisson kernels at an arbitrary scale -/

/-- Rescaling the Poisson kernel `a / (a² + t²)` to the kernel `1 / (1 + u²)`. -/
private theorem poisson_scale {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Integrable (fun u : ℝ => f (a * u) * (1 + u ^ 2)⁻¹)) :
    Integrable (fun t : ℝ => f t * (a / (a ^ 2 + t ^ 2))) ∧
      ∫ t : ℝ, f t * (a / (a ^ 2 + t ^ 2)) = ∫ u : ℝ, f (a * u) * (1 + u ^ 2)⁻¹ := by
  have hpt : ∀ u : ℝ, f (a * u) * (a / (a ^ 2 + (a * u) ^ 2)) =
      a⁻¹ * (f (a * u) * (1 + u ^ 2)⁻¹) := by
    intro u
    have h1 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have e : a / (a ^ 2 + (a * u) ^ 2) = a⁻¹ * (1 + u ^ 2)⁻¹ := by
      field_simp
    rw [e]; ring
  have hint' : Integrable (fun u : ℝ => f (a * u) * (a / (a ^ 2 + (a * u) ^ 2))) := by
    refine (hf.const_mul a⁻¹).congr (Eventually.of_forall fun u => ?_)
    exact (hpt u).symm
  have hint : Integrable (fun t : ℝ => f t * (a / (a ^ 2 + t ^ 2))) :=
    (integrable_comp_mul_left_iff (fun t : ℝ => f t * (a / (a ^ 2 + t ^ 2))) ha.ne').mp hint'
  refine ⟨hint, ?_⟩
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ => f t * (a / (a ^ 2 + t ^ 2))) a
  have h' : ∫ u : ℝ, a⁻¹ * (f (a * u) * (1 + u ^ 2)⁻¹) =
      |a⁻¹| • ∫ t : ℝ, f t * (a / (a ^ 2 + t ^ 2)) := by
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun u => (hpt u).symm)
  rw [integral_const_mul, abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at h'
  exact (mul_left_cancel₀ (inv_ne_zero ha.ne') h').symm

private theorem integral_poisson_kernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => a / (a ^ 2 + t ^ 2)) ∧ ∫ t : ℝ, a / (a ^ 2 + t ^ 2) = Real.pi := by
  have hf : Integrable (fun u : ℝ => (fun _ : ℝ => (1 : ℝ)) (a * u) * (1 + u ^ 2)⁻¹) := by
    simpa using integrable_inv_one_add_sq
  have h := poisson_scale (f := fun _ => (1 : ℝ)) ha hf
  simp only [one_mul] at h
  rw [integral_univ_inv_one_add_sq] at h
  exact h

/-- The Poisson integral of `Re H` at scale `a` on the line `Re s = σ` is `π Re H(σ + a)`. -/
private theorem poisson_scaled {H : ℂ → ℂ} {σ B a : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (hB0 : 0 ≤ B)
    (hH : DifferentiableOn ℂ H {s : ℂ | σ ≤ s.re})
    (hHg : ∀ s : ℂ, σ ≤ s.re → ‖H s‖ ≤ B * (1 + ‖s‖) ^ (1 / 2 : ℝ)) :
    Integrable (fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I)).re * (a / (a ^ 2 + t ^ 2))) ∧
      ∫ t : ℝ, (H ((σ : ℂ) + (t : ℂ) * I)).re * (a / (a ^ 2 + t ^ 2)) =
        Real.pi * (H ((σ + a : ℝ) : ℂ)).re := by
  obtain ⟨Ht, hHt⟩ : ∃ Ht : ℂ → ℂ, Ht = fun w : ℂ => H ((σ : ℂ) + (a : ℂ) * w) := ⟨_, rfl⟩
  have hmaps : ∀ w : ℂ, (0 : ℝ) ≤ w.re → σ ≤ ((σ : ℂ) + (a : ℂ) * w).re := by
    intro w hw
    have h : ((σ : ℂ) + (a : ℂ) * w).re = σ + a * w.re := by simp
    rw [h]
    nlinarith
  have hHtd : DifferentiableOn ℂ Ht {w : ℂ | (0 : ℝ) ≤ w.re} := by
    rw [hHt]
    intro w hw
    have h1 := hH ((σ : ℂ) + (a : ℂ) * w) (hmaps w hw)
    have h2 : DifferentiableWithinAt ℂ (fun w : ℂ => (σ : ℂ) + (a : ℂ) * w)
        {w : ℂ | (0 : ℝ) ≤ w.re} w := by fun_prop
    exact h1.comp w h2 (fun w' hw' => hmaps w' hw')
  have hHtg : ∀ w : ℂ, (0 : ℝ) ≤ w.re →
      ‖Ht w‖ ≤ B * (1 + σ + a) ^ (1 / 2 : ℝ) * (1 + ‖w‖) ^ (1 / 2 : ℝ) := by
    intro w hw
    rw [hHt]
    have h1 := hHg _ (hmaps w hw)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    have h2 : ‖(σ : ℂ) + (a : ℂ) * w‖ ≤ σ + a * ‖w‖ := by
      calc ‖(σ : ℂ) + (a : ℂ) * w‖ ≤ ‖(σ : ℂ)‖ + ‖(a : ℂ) * w‖ := norm_add_le _ _
        _ = σ + a * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hσ, abs_of_pos ha]
    have h3 : (1 + ‖(σ : ℂ) + (a : ℂ) * w‖) ^ (1 / 2 : ℝ) ≤
        ((1 + σ + a) * (1 + ‖w‖)) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      nlinarith [mul_nonneg hσ hw0]
    rw [Real.mul_rpow (by positivity) (by positivity)] at h3
    calc ‖H ((σ : ℂ) + (a : ℂ) * w)‖
        ≤ B * (1 + ‖(σ : ℂ) + (a : ℂ) * w‖) ^ (1 / 2 : ℝ) := h1
      _ ≤ B * ((1 + σ + a) ^ (1 / 2 : ℝ) * (1 + ‖w‖) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hB0
      _ = B * (1 + σ + a) ^ (1 / 2 : ℝ) * (1 + ‖w‖) ^ (1 / 2 : ℝ) := by ring
  obtain ⟨hint, heq⟩ := poisson_identity (σ := 0) (le_refl _) (by norm_num)
    (by positivity : (0 : ℝ) ≤ B * (1 + σ + a) ^ (1 / 2 : ℝ)) hHtd hHtg
  have hfun : ∀ u : ℝ, Ht (((0 : ℝ) : ℂ) + (u : ℂ) * I) =
      H ((σ : ℂ) + ((a * u : ℝ) : ℂ) * I) := by
    intro u
    rw [hHt]
    simp only []
    congr 1
    push_cast
    ring
  have hre_int : Integrable (fun u : ℝ =>
      (H ((σ : ℂ) + ((a * u : ℝ) : ℂ) * I)).re * (1 + u ^ 2)⁻¹) := by
    have h := Complex.reCLM.integrable_comp hint
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [Complex.reCLM_apply]
    rw [Complex.div_ofReal_re, div_eq_mul_inv, hfun u]
  have hre_eq : ∫ u : ℝ, (H ((σ : ℂ) + ((a * u : ℝ) : ℂ) * I)).re * (1 + u ^ 2)⁻¹ =
      Real.pi * (H ((σ + a : ℝ) : ℂ)).re := by
    have h := Complex.reCLM.integral_comp_comm hint
    rw [heq, Complex.reCLM_apply] at h
    have e1 : ((Real.pi : ℂ) * Ht (((0 + 1 : ℝ)) : ℂ)).re =
        Real.pi * (H ((σ + a : ℝ) : ℂ)).re := by
      rw [Complex.re_ofReal_mul, hHt]
      simp only []
      congr 3
      push_cast
      ring
    rw [e1] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Complex.reCLM_apply]
    rw [Complex.div_ofReal_re, div_eq_mul_inv, hfun u]
  have hfin := poisson_scale (f := fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I)).re) ha hre_int
  rw [hre_eq] at hfin
  exact hfin

/-- The Poisson integral of `log (c (|t| + 4))` at scale `a ≥ 1`. -/
private theorem log_poisson_scaled {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Integrable (fun t : ℝ => Real.log (c * (|t| + 4)) * (a / (a ^ 2 + t ^ 2))) ∧
      ∫ t : ℝ, Real.log (c * (|t| + 4)) * (a / (a ^ 2 + t ^ 2)) ≤
        Real.pi * (Real.log c + Real.log (a + 4)) +
          ∫ u : ℝ, Real.log (|u| + 4) * (1 + u ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hpt : ∀ u : ℝ, Real.log (c * (|a * u| + 4)) * (1 + u ^ 2)⁻¹ ≤
      (Real.log c + Real.log (a + 4)) * (1 + u ^ 2)⁻¹ +
        Real.log (|u| + 4) * (1 + u ^ 2)⁻¹ := by
    intro u
    have hu0 : 0 ≤ |u| := abs_nonneg u
    have hP : 0 < (1 + u ^ 2)⁻¹ := by positivity
    have h1 : |a * u| = a * |u| := by rw [abs_mul, abs_of_pos ha0]
    have h2 : Real.log (c * (|a * u| + 4)) ≤
        Real.log c + Real.log (a + 4) + Real.log (|u| + 4) := by
      have h3 : a * |u| + 4 ≤ (a + 4) * (|u| + 4) := by nlinarith
      have e1 : Real.log (c * (a * |u| + 4)) = Real.log c + Real.log (a * |u| + 4) :=
        Real.log_mul hc0.ne' (by positivity)
      have e2 : Real.log ((a + 4) * (|u| + 4)) = Real.log (a + 4) + Real.log (|u| + 4) :=
        Real.log_mul (by positivity) (by positivity)
      have h4 := Real.log_le_log (by positivity) h3
      rw [h1, e1]
      linarith
    nlinarith
  have hnn : ∀ u : ℝ, 0 ≤ Real.log (c * (|a * u| + 4)) * (1 + u ^ 2)⁻¹ := by
    intro u
    have h1 : (1 : ℝ) ≤ c * (|a * u| + 4) := by nlinarith [abs_nonneg (a * u)]
    exact mul_nonneg (Real.log_nonneg h1) (by positivity)
  have hdom : Integrable (fun u : ℝ => (Real.log c + Real.log (a + 4)) * (1 + u ^ 2)⁻¹ +
      Real.log (|u| + 4) * (1 + u ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.const_mul _).add integrable_log_div
  have hcont : Continuous (fun u : ℝ => Real.log (c * (|a * u| + 4)) * (1 + u ^ 2)⁻¹) := by
    apply Continuous.mul
    · exact Continuous.log (by fun_prop) (fun u => by positivity)
    · exact Continuous.inv₀ (by fun_prop) (fun u => by positivity)
  have hf : Integrable (fun u : ℝ => Real.log (c * (|a * u| + 4)) * (1 + u ^ 2)⁻¹) := by
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u)]
    exact hpt u
  obtain ⟨hint, heq⟩ := poisson_scale (f := fun t : ℝ => Real.log (c * (|t| + 4))) ha0 hf
  refine ⟨hint, ?_⟩
  rw [heq]
  calc ∫ u : ℝ, Real.log (c * (|a * u| + 4)) * (1 + u ^ 2)⁻¹
      ≤ ∫ u : ℝ, ((Real.log c + Real.log (a + 4)) * (1 + u ^ 2)⁻¹ +
          Real.log (|u| + 4) * (1 + u ^ 2)⁻¹) := integral_mono hf hdom hpt
    _ = Real.pi * (Real.log c + Real.log (a + 4)) +
          ∫ u : ℝ, Real.log (|u| + 4) * (1 + u ^ 2)⁻¹ := by
        rw [integral_add (integrable_inv_one_add_sq.const_mul _) integrable_log_div,
          integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

/-! ### A dyadic sum of Poisson kernels -/

/-- `∑_{j ≤ J} 2^j / (4^j + t²)`, which is `≍ min (1/(1+|t|), 2^J/t²)`. -/
private noncomputable def dyK (J : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)

private theorem dyK_term_nonneg (j : ℕ) (t : ℝ) :
    0 ≤ (2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2) := by positivity

private theorem dyK_neg (J : ℕ) (t : ℝ) : dyK J (-t) = dyK J t := by
  unfold dyK
  simp only [neg_sq]

private theorem exists_dyadic (J : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (2 : ℝ) ^ J →
    ∃ j : ℕ, j ≤ J ∧ u ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * (1 + u) := by
  induction J with
  | zero =>
    intro u hu0 hu
    exact ⟨0, le_refl _, hu, by rw [pow_zero]; linarith⟩
  | succ J ih =>
    intro u hu0 hu
    by_cases h : u ≤ (2 : ℝ) ^ J
    · obtain ⟨j, hj, h1, h2⟩ := ih u hu0 h
      exact ⟨j, by omega, h1, h2⟩
    · refine ⟨J + 1, le_refl _, hu, ?_⟩
      have h' : (2 : ℝ) ^ J < u := not_le.mp h
      rw [pow_succ]
      linarith

private theorem dyK_ge_of_le {J : ℕ} {t : ℝ} (ht : |t| ≤ (2 : ℝ) ^ J) :
    1 / (4 * (1 + |t|)) ≤ dyK J t := by
  obtain ⟨j, hj, h1, h2⟩ := exists_dyadic J |t| (abs_nonneg t) ht
  have hA : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hterm : 1 / (4 * (1 + |t|)) ≤ (2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht2 : t ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ ht0 h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 hA.le]
  refine hterm.trans ?_
  unfold dyK
  exact Finset.single_le_sum (f := fun j => (2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))
    (fun i _ => dyK_term_nonneg i t) (Finset.mem_range.mpr (by omega))

private theorem dyK_ge_of_ge {J : ℕ} {t : ℝ} (ht : (2 : ℝ) ^ J ≤ |t|) :
    (2 : ℝ) ^ J / (2 * t ^ 2) ≤ dyK J t := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hA2 : ((2 : ℝ) ^ J) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ hA.le ht 2
  have hterm : (2 : ℝ) ^ J / (2 * t ^ 2) ≤ (2 : ℝ) ^ J / (((2 : ℝ) ^ J) ^ 2 + t ^ 2) :=
    div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
  refine hterm.trans ?_
  unfold dyK
  exact Finset.single_le_sum (f := fun j => (2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))
    (fun i _ => dyK_term_nonneg i t) (Finset.mem_range.mpr (by omega))

private theorem dyK_nonneg (J : ℕ) (t : ℝ) : 0 ≤ dyK J t :=
  Finset.sum_nonneg fun j _ => dyK_term_nonneg j t

private theorem integral_mul_dyK {f : ℝ → ℝ} (J : ℕ)
    (hf : ∀ j ∈ Finset.range (J + 1),
      Integrable (fun t : ℝ => f t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)))) :
    Integrable (fun t : ℝ => f t * dyK J t) ∧
      ∫ t : ℝ, f t * dyK J t =
        ∑ j ∈ Finset.range (J + 1),
          ∫ t : ℝ, f t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)) := by
  have e : (fun t : ℝ => f t * dyK J t) = fun t : ℝ =>
      ∑ j ∈ Finset.range (J + 1), f t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)) := by
    funext t; unfold dyK; rw [Finset.mul_sum]
  rw [e]
  exact ⟨integrable_finsetSum _ hf, integral_finsetSum _ hf⟩

private theorem integral_dyK (J : ℕ) :
    Integrable (fun t : ℝ => dyK J t) ∧ ∫ t : ℝ, dyK J t = ((J : ℝ) + 1) * Real.pi := by
  have h := integral_mul_dyK (f := fun _ => (1 : ℝ)) J (fun j _ => by
    simpa using (integral_poisson_kernel (a := (2 : ℝ) ^ j) (by positivity)).1)
  simp only [one_mul] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, Finset.sum_congr rfl (fun j _ =>
    (integral_poisson_kernel (a := (2 : ℝ) ^ j) (by positivity)).2), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### The kernel of a narrow trapezoidal weight -/

/-- `(λ^w - λ) / (w (w - 1))`, the Mellin kernel of the weight `(λ/u - 1)⁺ - λ (1/u - 1)⁺`. -/
private noncomputable def kapL (lam : ℝ) (w : ℂ) : ℂ :=
  (cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)) / (w * (w - 1))

private theorem kapL_conj (lam : ℝ) (w : ℂ) :
    (starRingEnd ℂ) (kapL lam w) = kapL lam ((starRingEnd ℂ) w) := by
  unfold kapL
  rw [map_div₀, map_sub, map_mul, map_sub, map_one, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

private theorem norm_exp_log_sub_le {lam : ℝ} (h1 : 1 < lam) (h2 : lam ≤ 2) {w : ℂ} (hw : w.re ≤ 1) :
    ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ ≤ 4 ∧
      ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ ≤ 4 * (‖w - 1‖ * (lam - 1)) := by
  have hlam0 : 0 < lam := by linarith
  have hL0 : 0 ≤ Real.log lam := Real.log_nonneg h1.le
  have hL1 : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos hlam0
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (w - 1) * (Real.log lam : ℂ) := ⟨_, rfl⟩
  have hlamc : (lam : ℂ) = cexp (Real.log lam : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hlam0]
  have e : cexp (w * (Real.log lam : ℂ)) - (lam : ℂ) = (lam : ℂ) * (cexp z - 1) := by
    have e1 : w * (Real.log lam : ℂ) = (Real.log lam : ℂ) + z := by rw [hz]; ring
    rw [e1, Complex.exp_add, ← hlamc]; ring
  have hzre : z.re ≤ 0 := by
    rw [hz, Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hL0
  have hzn : ‖z‖ = ‖w - 1‖ * Real.log lam := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
  have hX0 : 0 ≤ ‖cexp z - 1‖ := norm_nonneg _
  have hb1 : ‖cexp z - 1‖ ≤ 2 := by
    have h3 : ‖cexp z‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hzre
    calc ‖cexp z - 1‖ ≤ ‖cexp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hb2 : ‖cexp z - 1‖ ≤ 2 * ‖z‖ := by
    by_cases h : ‖z‖ ≤ 1
    · exact Complex.norm_exp_sub_one_le h
    · have h' : 1 < ‖z‖ := not_le.mp h
      linarith
  have hln : ‖(lam : ℂ)‖ = lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]
  have hprod : lam * ‖cexp z - 1‖ ≤ 2 * ‖cexp z - 1‖ :=
    mul_le_mul_of_nonneg_right h2 hX0
  rw [e, norm_mul, hln]
  constructor
  · linarith
  · rw [hzn] at hb2
    have h3 : ‖w - 1‖ * Real.log lam ≤ ‖w - 1‖ * (lam - 1) :=
      mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)
    linarith

private theorem norm_lower_of_re {w : ℂ} (hw1 : 1 / 2 ≤ w.re) (hw2 : w.re ≤ 3 / 4) :
    (1 + |w.im|) / 3 ≤ ‖w‖ ∧ (1 + |w.im|) / 5 ≤ ‖w - 1‖ := by
  constructor
  · have hr := Complex.abs_re_le_norm w
    have hi := Complex.abs_im_le_norm w
    have := le_abs_self w.re
    linarith
  · have hr := Complex.abs_re_le_norm (w - 1)
    have hi := Complex.abs_im_le_norm (w - 1)
    rw [Complex.sub_re, Complex.one_re] at hr
    rw [Complex.sub_im, Complex.one_im, sub_zero] at hi
    have := neg_abs_le (w.re - 1)
    linarith

/-- For `λ = 1 + 2^{-J}` the kernel is dominated by `(λ - 1)` times the dyadic Poisson sum. -/
private theorem norm_kapL_le {lam : ℝ} (h1 : 1 < lam) (h2 : lam ≤ 2) {J : ℕ}
    (hJ : (lam - 1) * (2 : ℝ) ^ J = 1) {w : ℂ} (hw1 : 1 / 2 ≤ w.re) (hw2 : w.re ≤ 3 / 4) :
    ‖kapL lam w‖ ≤ (lam - 1) * (120 * dyK J w.im) := by
  obtain ⟨hn1, hn2⟩ := norm_exp_log_sub_le h1 h2 (w := w) (by linarith)
  obtain ⟨hwn1, hwn2⟩ := norm_lower_of_re hw1 hw2
  have hη : 0 < lam - 1 := by linarith
  have ha0 : 0 ≤ |w.im| := abs_nonneg _
  have hw0 : 0 < ‖w‖ := by linarith
  have hw10 : 0 < ‖w - 1‖ := by linarith
  have hN0 : 0 ≤ ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ := norm_nonneg _
  have hdy0 : 0 ≤ dyK J w.im := dyK_nonneg J _
  unfold kapL
  rw [norm_div, norm_mul]
  by_cases ht : |w.im| ≤ (2 : ℝ) ^ J
  · have hd := dyK_ge_of_le ht
    have h3 : ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ / (‖w‖ * ‖w - 1‖) ≤
        4 * (lam - 1) / ‖w‖ := by
      rw [div_le_div_iff₀ (by positivity) hw0]
      nlinarith [mul_le_mul_of_nonneg_right hn2 hw0.le]
    have h4 : 4 * (lam - 1) / ‖w‖ ≤ 12 * (lam - 1) / (1 + |w.im|) := by
      rw [div_le_div_iff₀ hw0 (by positivity)]
      nlinarith
    have h5 : 12 * (lam - 1) / (1 + |w.im|) = (lam - 1) * (48 * (1 / (4 * (1 + |w.im|)))) := by
      field_simp
      ring
    calc ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ / (‖w‖ * ‖w - 1‖)
        ≤ 4 * (lam - 1) / ‖w‖ := h3
      _ ≤ 12 * (lam - 1) / (1 + |w.im|) := h4
      _ = (lam - 1) * (48 * (1 / (4 * (1 + |w.im|)))) := h5
      _ ≤ (lam - 1) * (120 * dyK J w.im) := by
          apply mul_le_mul_of_nonneg_left _ hη.le
          linarith
  · have ht' : (2 : ℝ) ^ J ≤ |w.im| := (not_le.mp ht).le
    have hd := dyK_ge_of_ge ht'
    have hA : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have hti : 0 < |w.im| := lt_of_lt_of_le hA ht'
    have ht2 : 0 < w.im ^ 2 := by rw [← sq_abs]; positivity
    have hden : w.im ^ 2 / 15 ≤ ‖w‖ * ‖w - 1‖ := by
      have h5 : (1 + |w.im|) / 3 * ((1 + |w.im|) / 5) ≤ ‖w‖ * ‖w - 1‖ :=
        mul_le_mul hwn1 hwn2 (by positivity) (norm_nonneg _)
      have h6 : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
      nlinarith
    have h3 : ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ / (‖w‖ * ‖w - 1‖) ≤ 60 / w.im ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) ht2]
      nlinarith [mul_le_mul_of_nonneg_right hn1 ht2.le]
    have h5 : (lam - 1) * (120 * ((2 : ℝ) ^ J / (2 * w.im ^ 2))) = 60 / w.im ^ 2 := by
      have e : (lam - 1) * (120 * ((2 : ℝ) ^ J / (2 * w.im ^ 2))) =
          60 * ((lam - 1) * (2 : ℝ) ^ J) / w.im ^ 2 := by
        field_simp
        ring
      rw [e, hJ, mul_one]
    calc ‖cexp (w * (Real.log lam : ℂ)) - (lam : ℂ)‖ / (‖w‖ * ‖w - 1‖)
        ≤ 60 / w.im ^ 2 := h3
      _ = (lam - 1) * (120 * ((2 : ℝ) ^ J / (2 * w.im ^ 2))) := h5.symm
      _ ≤ (lam - 1) * (120 * dyK J w.im) := by
          apply mul_le_mul_of_nonneg_left _ hη.le
          linarith

/-! ### The reflected integral for the narrow kernel -/

private theorem reflected_integral_bound_L {H : ℂ → ℂ} {σ B y lam : ℝ} {Kb : ℝ → ℝ}
    (hσ : 1 / 2 < σ) (hσ' : σ ≤ 3 / 4) (hy : 1 ≤ y) (hlam : 1 < lam) (hlam2 : lam ≤ 2)
    (hB0 : 0 ≤ B)
    (hH : DifferentiableOn ℂ H {s : ℂ | σ ≤ s.re})
    (hHg : ∀ s : ℂ, σ ≤ s.re → ‖H s‖ ≤ B * (1 + ‖s‖) ^ (1 / 2 : ℝ))
    (hKb : ∀ t : ℝ, ‖kapL lam ((σ : ℂ) - (t : ℂ) * I)‖ ≤ Kb t) (hKbi : Integrable Kb) :
    Integrable (fun t : ℝ => H ((σ : ℂ) + (t : ℂ) * I) *
        (cexp (-((t : ℂ) * I) * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) - (t : ℂ) * I))) ∧
      ‖∫ t : ℝ, H ((σ : ℂ) + (t : ℂ) * I) *
        (cexp (-((t : ℂ) * I) * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) - (t : ℂ) * I))‖ ≤
        ‖H (2 * (σ : ℂ))‖ * ∫ t : ℝ, Kb t := by
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 2 * (σ : ℂ) := ⟨_, rfl⟩
  rw [← ha]
  have hare : a.re = 2 * σ := by rw [ha]; simp
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ℂ, V = fun s : ℂ =>
      -(cexp (((σ : ℂ) - s) * (Real.log y : ℂ)) *
        ((cexp ((2 * (σ : ℂ) - s) * (Real.log lam : ℂ)) - (lam : ℂ)) /
          (2 * (σ : ℂ) - s - 1))) := ⟨_, rfl⟩
  have hlow : ∀ s : ℂ, σ ≤ s.re → (1 + ‖s‖) / 7 ≤ ‖2 * (σ : ℂ) - s - 1‖ := by
    intro s hs
    have h1 : 1 / 4 ≤ ‖2 * (σ : ℂ) - s - 1‖ := by
      have h := Complex.abs_re_le_norm (2 * (σ : ℂ) - s - 1)
      have hre : (2 * (σ : ℂ) - s - 1).re = 2 * σ - s.re - 1 := by simp
      rw [hre] at h
      have h' := neg_abs_le (2 * σ - s.re - 1)
      linarith
    have h2 : ‖s‖ - 1 / 2 ≤ ‖2 * (σ : ℂ) - s - 1‖ := by
      have e : 2 * (σ : ℂ) - s - 1 = -(s - ((2 * σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [e, norm_neg]
      have h3 := norm_sub_norm_le s ((2 * σ - 1 : ℝ) : ℂ)
      have h4 : ‖((2 * σ - 1 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      linarith
    linarith
  have hVd : DifferentiableOn ℂ V {s : ℂ | σ ≤ s.re} := by
    intro s hs
    have hne : 2 * (σ : ℂ) - s - 1 ≠ 0 := by
      intro h
      have h1 := hlow s hs
      rw [h, norm_zero] at h1
      have h2 : 0 ≤ ‖s‖ := norm_nonneg s
      linarith
    rw [hV]
    have h1 : DifferentiableAt ℂ (fun s : ℂ => cexp (((σ : ℂ) - s) * (Real.log y : ℂ))) s := by
      fun_prop
    have h2 : DifferentiableAt ℂ
        (fun s : ℂ => cexp ((2 * (σ : ℂ) - s) * (Real.log lam : ℂ)) - (lam : ℂ)) s := by
      fun_prop
    have h3 : DifferentiableAt ℂ (fun s : ℂ => 2 * (σ : ℂ) - s - 1) s := by fun_prop
    exact ((h1.mul (h2.div h3 hne)).neg).differentiableWithinAt
  have hVg : ∀ s : ℂ, σ ≤ s.re → ‖V s‖ ≤ 28 * (1 + ‖s‖) ^ (-1 : ℝ) := by
    intro s hs
    rw [hV]
    simp only [norm_neg, norm_mul, norm_div]
    have h1 : ‖cexp (((σ : ℂ) - s) * (Real.log y : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (((σ : ℂ) - s) * (Real.log y : ℂ)).re = (σ - s.re) * Real.log y := by simp
      rw [hre, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hly
    have h2 : ‖cexp ((2 * (σ : ℂ) - s) * (Real.log lam : ℂ)) - (lam : ℂ)‖ ≤ 4 := by
      apply (norm_exp_log_sub_le hlam hlam2 _).1
      have hre : (2 * (σ : ℂ) - s).re = 2 * σ - s.re := by simp
      rw [hre]; linarith
    have h4 := hlow s hs
    have hu : 0 < 1 + ‖s‖ := by positivity
    rw [Real.rpow_neg_one]
    calc ‖cexp (((σ : ℂ) - s) * (Real.log y : ℂ))‖ *
          (‖cexp ((2 * (σ : ℂ) - s) * (Real.log lam : ℂ)) - (lam : ℂ)‖ /
            ‖2 * (σ : ℂ) - s - 1‖)
        ≤ 1 * (4 / ((1 + ‖s‖) / 7)) := by
          apply mul_le_mul h1 _ (by positivity) (by norm_num)
          exact div_le_div₀ (by norm_num) h2 (by positivity) h4
      _ = 28 * (1 + ‖s‖)⁻¹ := by field_simp; ring
  obtain ⟨hint, hzero⟩ := integral_sub_const_mul_kernel (a := a) (by linarith : (0 : ℝ) ≤ σ)
    (by rw [hare]; linarith) hB0 (by norm_num : (0 : ℝ) ≤ 28) hH hVd hHg hVg
  have hw0 : ∀ t : ℝ, (σ : ℂ) - (t : ℂ) * I ≠ 0 := by
    intro t h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hw1 : ∀ t : ℝ, (σ : ℂ) - (t : ℂ) * I - 1 ≠ 0 := by
    intro t h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℂ, K = fun t : ℝ =>
      cexp (-((t : ℂ) * I) * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) - (t : ℂ) * I) := ⟨_, rfl⟩
  have key : ∀ t : ℝ, V ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I - a) = K t := by
    intro t
    have h0 := hw0 t
    have h1 := hw1 t
    have e1 : (σ : ℂ) - ((σ : ℂ) + (t : ℂ) * I) = -((t : ℂ) * I) := by ring
    have e2 : 2 * (σ : ℂ) - ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) - (t : ℂ) * I := by ring
    have e3 : (σ : ℂ) + (t : ℂ) * I - a = -((σ : ℂ) - (t : ℂ) * I) := by rw [ha]; ring
    rw [hV, hK]
    simp only []
    rw [e1, e2, e3]
    unfold kapL
    field_simp
  have hfun : (fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) *
        (V ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I - a))) =
      fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) * K t := by
    funext t; rw [key]
  rw [hfun] at hint hzero
  have hKb' : ∀ t : ℝ, ‖K t‖ ≤ Kb t := by
    intro t
    rw [hK]
    simp only []
    rw [norm_mul, norm_exp_neg_I_mul, one_mul]
    exact hKb t
  have hKc : Continuous K := by
    rw [hK]
    apply Continuous.mul (by fun_prop)
    unfold kapL
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t
    exact mul_ne_zero (hw0 t) (hw1 t)
  have hKi : Integrable K :=
    hKbi.mono' hKc.aestronglyMeasurable (Eventually.of_forall hKb')
  have hnK : ‖∫ t : ℝ, K t‖ ≤ ∫ t : ℝ, Kb t :=
    norm_integral_le_of_norm_le hKbi (Eventually.of_forall hKb')
  have hstmt : (fun t : ℝ => H ((σ : ℂ) + (t : ℂ) * I) *
        (cexp (-((t : ℂ) * I) * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) - (t : ℂ) * I))) =
      fun t : ℝ => (H ((σ : ℂ) + (t : ℂ) * I) - H a) * K t + H a * K t := by
    funext t; rw [hK]; ring
  rw [hstmt]
  refine ⟨hint.add (hKi.const_mul (H a)), ?_⟩
  rw [integral_add hint (hKi.const_mul (H a)), hzero, zero_add, integral_const_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hnK (norm_nonneg _)

/-! ### The ramp sum of a nonprincipal character with a narrow window -/

set_option maxHeartbeats 1600000 in
/-- **The main estimate.** Under GRH, for a nonprincipal character `χ mod q`, `λ = 1 + 2^{-J}`
and `y > 1`, the sum `∑ Λ(n) χ(n) w(n/y)` with the trapezoidal weight
`w(u) = (λ/u - 1)⁺ - λ (1/u - 1)⁺` (equal to `λ - 1` on `(0, 1]`, vanishing beyond `λ`) is
`O((λ - 1) √y (J + 1)²)`. -/
private theorem uniformRamp (hGRH : GRHStatement) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (J : ℕ) (y : ℝ), 1 < y →
      ‖rampC χ ((1 + ((2 : ℝ) ^ J)⁻¹) * y) -
          ((1 + ((2 : ℝ) ^ J)⁻¹ : ℝ) : ℂ) * rampC χ y‖ ≤
        C * ((2 : ℝ) ^ J)⁻¹ * Real.sqrt y * ((J : ℝ) + 1) * (Real.log (56*q)+((J:ℝ)+1)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = ∫ t : ℝ, Real.log (|t| + 4) * (1 + t ^ 2)⁻¹ := ⟨_, rfl⟩
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : ℝ, CJ = 240 * Real.pi * 64 +
       480 * 22397500 * (4 * Real.pi + |c₁|) + 120 * Real.pi * 64 := ⟨_, rfl⟩
  have hCJ0 : 0 < CJ := by rw [hCJ]; positivity
  refine ⟨CJ / Real.pi, by positivity, ?_⟩
  intro q inst χ hχ J y hy
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨Lq, hLq⟩ : ∃ Lq : ℝ, Lq = Real.log (56 * q) := ⟨_, rfl⟩
  have hLq0 : 0 ≤ Lq := by rw [hLq]; exact Real.log_nonneg (by linarith)
  rw [← hLq]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ((2 : ℝ) ^ J)⁻¹ := ⟨_, rfl⟩
  rw [← hη]
  have hpJ : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; exact inv_le_one_of_one_le₀ hpJ
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 + η := ⟨_, rfl⟩
  rw [← hlam]
  have hlam1 : 1 < lam := by rw [hlam]; linarith
  have hlam2 : lam ≤ 2 := by rw [hlam]; linarith
  have hlam0 : 0 < lam := by linarith
  have hlm : lam - 1 = η := by rw [hlam]; ring
  have hJ : (lam - 1) * (2 : ℝ) ^ J = 1 := by
    rw [hlm, hη]; exact inv_mul_cancel₀ (by positivity)
  obtain ⟨Jr, hJr⟩ : ∃ Jr : ℝ, Jr = (J : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hJr]
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hJr1 : 1 ≤ Jr := by rw [hJr]; linarith
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the abscissa `σ = 1/2 + δ`, chosen so that `y ^ σ ≤ 2 √y`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (1 / 4) (Real.log 2 / Real.log y) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by norm_num) (div_pos hl2 hlogy)
  have hδ1 : δ ≤ 1 / 4 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ * Real.log y ≤ Real.log 2 := by
    have h : δ ≤ Real.log 2 / Real.log y := by rw [hδ]; exact min_le_right _ _
    calc δ * Real.log y ≤ Real.log 2 / Real.log y * Real.log y :=
          mul_le_mul_of_nonneg_right h hlogy.le
      _ = Real.log 2 := div_mul_cancel₀ _ hlogy.ne'
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 1 / 2 + δ := ⟨_, rfl⟩
  have hσ : 1 / 2 < σ := by rw [hσdef]; linarith
  have hσ' : σ ≤ 3 / 4 := by rw [hσdef]; linarith
  have hyσ : Real.exp (σ * Real.log y) ≤ 2 * Real.sqrt y := by
    have h1 : Real.exp (1 / 2 * Real.log y) = Real.sqrt y := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0, mul_comm]
    have h2 : Real.exp (δ * Real.log y) ≤ 2 := by
      calc Real.exp (δ * Real.log y) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hδ2
        _ = 2 := Real.exp_log (by norm_num)
    rw [hσdef, add_mul, Real.exp_add, h1]
    nlinarith [Real.sqrt_nonneg y, Real.exp_pos (δ * Real.log y)]
  -- the function `H = L'/L`
  obtain ⟨H, hHdef⟩ : ∃ H : ℂ → ℂ, H = logDeriv (DirichletCharacter.LFunction χ) := ⟨_, rfl⟩
  have hHd : DifferentiableOn ℂ H {s : ℂ | σ ≤ s.re} := by
    rw [hHdef]
    exact (logDeriv_differentiableOn hGRH χ hχ).mono (fun s hs => lt_of_lt_of_le hσ hs)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 16 / δ ^ 2 * (2 * Real.sqrt (40 * q)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hHg : ∀ s : ℂ, σ ≤ s.re → ‖H s‖ ≤ B * (1 + ‖s‖) ^ (1 / 2 : ℝ) := by
    intro s hs
    have h1 := logDeriv_bound_all hGRH χ hχ δ hδ0 (by linarith) s (by rw [← hσdef]; exact hs)
    have hn : 0 ≤ ‖s‖ := norm_nonneg s
    have hX : (0 : ℝ) < 8 * q * (‖s‖ + 5) := by positivity
    have h2 : Real.log (8 * q * (‖s‖ + 5)) ≤
        2 * Real.sqrt (40 * q) * (1 + ‖s‖) ^ (1 / 2 : ℝ) := by
      have h3 := log_le_two_sqrt hX
      have h4 : Real.sqrt (8 * q * (‖s‖ + 5)) ≤ Real.sqrt (40 * q * (1 + ‖s‖)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h5 : Real.sqrt (40 * q * (1 + ‖s‖)) = Real.sqrt (40 * q) * Real.sqrt (1 + ‖s‖) :=
        Real.sqrt_mul (by positivity) _
      rw [h5] at h4
      rw [← Real.sqrt_eq_rpow]
      linarith
    rw [hHdef, hBdef]
    calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖
        ≤ 16 / δ ^ 2 * Real.log (8 * q * (‖s‖ + 5)) := h1
      _ ≤ 16 / δ ^ 2 * (2 * Real.sqrt (40 * q) * (1 + ‖s‖) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 16 / δ ^ 2 * (2 * Real.sqrt (40 * q)) * (1 + ‖s‖) ^ (1 / 2 : ℝ) := by ring
  have hval : ∀ w : ℂ, 1 ≤ w.re → ‖H w‖ ≤ 64 * Real.log (8 * q * (‖w‖ + 5)) := by
    intro w hw1
    have h1 := logDeriv_bound_all hGRH χ hχ (1 / 2) (by norm_num) (by norm_num) w (by linarith)
    rw [hHdef]
    calc ‖logDeriv (DirichletCharacter.LFunction χ) w‖
        ≤ 16 / (1 / 2) ^ 2 * Real.log (8 * q * (‖w‖ + 5)) := h1
      _ = 64 * Real.log (8 * q * (‖w‖ + 5)) := by norm_num
  have hlogpJ : Real.log ((2 : ℝ) ^ J) ≤ J := by
    rw [Real.log_pow]
    have h := Real.log_two_lt_d9
    nlinarith
  -- the values of `H` at the Poisson scales
  have hHscale : ∀ j ∈ Finset.range (J + 1),
      (H ((σ + (2 : ℝ) ^ j : ℝ) : ℂ)).re ≤ 64 * (Lq + Jr) := by
    intro j hj
    have hjJ : j ≤ J := by have := Finset.mem_range.mp hj; omega
    have hA : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h1 := hval ((σ + (2 : ℝ) ^ j : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith)
    have hn : ‖((σ + (2 : ℝ) ^ j : ℝ) : ℂ)‖ = σ + (2 : ℝ) ^ j := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hn] at h1
    have h2 : Real.log (8 * q * (σ + (2 : ℝ) ^ j + 5)) ≤ Lq + J := by
      have h5 : σ + (2 : ℝ) ^ j + 5 ≤ 7 * (2 : ℝ) ^ J := by linarith
      have h3 : 8 * q * (σ + (2 : ℝ) ^ j + 5) ≤ 56 * q * (2 : ℝ) ^ J := by
        calc 8 * q * (σ + (2 : ℝ) ^ j + 5) ≤ 8 * q * (7 * (2 : ℝ) ^ J) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = 56 * q * (2 : ℝ) ^ J := by ring
      have h4 := Real.log_le_log (by positivity) h3
      have e : Real.log (56 * q * (2 : ℝ) ^ J) = Real.log (56 * q) + Real.log ((2 : ℝ) ^ J) :=
        Real.log_mul (by positivity) (by positivity)
      rw [hLq]; linarith
    calc (H ((σ + (2 : ℝ) ^ j : ℝ) : ℂ)).re ≤ ‖H ((σ + (2 : ℝ) ^ j : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ 64 * Real.log (8 * q * (σ + (2 : ℝ) ^ j + 5)) := h1
      _ ≤ 64 * (Lq + J) := by linarith
      _ ≤ 64 * (Lq + Jr) := by rw [hJr]; linarith
  -- the kernel on the line and its majorant
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ → ℂ, m = fun t : ℝ =>
      cexp ((t : ℂ) * I * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) + (t : ℂ) * I) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ → ℝ, K = fun t : ℝ => (lam - 1) * (120 * dyK J t) := ⟨_, rfl⟩
  have hmb : ∀ t : ℝ, ‖m t‖ ≤ K t := by
    intro t
    rw [hmdef, hKdef]
    simp only []
    rw [norm_mul, norm_exp_I_mul, one_mul]
    have h2 := norm_kapL_le hlam1 hlam2 hJ (w := (σ : ℂ) + (t : ℂ) * I)
      (by rw [re_line]; linarith) (by rw [re_line]; linarith)
    rw [im_line] at h2
    exact h2
  have hKb : ∀ t : ℝ, ‖kapL lam ((σ : ℂ) - (t : ℂ) * I)‖ ≤ K t := by
    intro t
    rw [hKdef]
    simp only []
    have h2 := norm_kapL_le hlam1 hlam2 hJ (w := (σ : ℂ) - (t : ℂ) * I)
      (by simp; linarith) (by simp; linarith)
    have him : ((σ : ℂ) - (t : ℂ) * I).im = -t := by simp
    rw [him, dyK_neg] at h2
    exact h2
  have hKi : Integrable K := by
    rw [hKdef]
    exact ((integral_dyK J).1.const_mul 120).const_mul (lam - 1)
  have hKint : ∫ t : ℝ, K t = η * (120 * (Jr * Real.pi)) := by
    rw [hKdef, integral_const_mul, integral_const_mul, (integral_dyK J).2, hJr, hlm]
  have hmconj : ∀ t : ℝ, (starRingEnd ℂ) (m t) =
      cexp (-((t : ℂ) * I) * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) - (t : ℂ) * I) := by
    intro t
    have e1 : (starRingEnd ℂ) ((t : ℂ) * I * (Real.log y : ℂ)) =
        -((t : ℂ) * I) * (Real.log y : ℂ) := by
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have e2 : (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) - (t : ℂ) * I := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        sub_eq_add_neg]
    rw [hmdef]
    simp only []
    rw [map_mul, kapL_conj, ← Complex.exp_conj, e1, e2]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℂ, G = fun t : ℝ => H ((σ : ℂ) + (t : ℂ) * I) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ → ℝ,
      ℓ = fun t : ℝ => 22397500 * Real.log (50 * q * (|t| + 4)) := ⟨_, rfl⟩
  have hpos : ∀ t, 0 ≤ (G t).re + ℓ t := by
    intro t
    have h := re_logDeriv_ge hGRH χ hχ σ t hσ (by linarith)
    rw [hGdef, hℓdef, hHdef]
    simp only []
    linarith
  have hℓ0 : ∀ t, 0 ≤ ℓ t := by
    intro t
    rw [hℓdef]
    simp only []
    have h1 : (1 : ℝ) ≤ 50 * q * (|t| + 4) := by nlinarith [abs_nonneg t]
    have h2 := Real.log_nonneg h1
    positivity
  -- the Poisson integrals of `Re G`
  have hGscale : ∀ j ∈ Finset.range (J + 1),
      Integrable (fun t : ℝ => (G t).re * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))) ∧
        ∫ t : ℝ, (G t).re * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)) =
          Real.pi * (H ((σ + (2 : ℝ) ^ j : ℝ) : ℂ)).re := by
    intro j _
    rw [hGdef]
    exact poisson_scaled (by linarith : (0 : ℝ) ≤ σ) (by positivity) hB0 hHd hHg
  obtain ⟨hGdy_i, hGdy_e⟩ := integral_mul_dyK (f := fun t => (G t).re) J
    (fun j hj => (hGscale j hj).1)
  have hcard : ((J + 1 : ℕ) : ℝ) = Jr := by rw [hJr]; push_cast; ring
  have hGK : Integrable (fun t : ℝ => (G t).re * K t) := by
    refine (hGdy_i.const_mul ((lam - 1) * 120)).congr (Eventually.of_forall fun t => ?_)
    rw [hKdef]
    simp only []
    ring
  have hGKint : ∫ t : ℝ, (G t).re * K t ≤
      η * (120 * (Jr * (Real.pi * (64 * (Lq + Jr))))) := by
    have e : (fun t : ℝ => (G t).re * K t) =
        fun t : ℝ => (lam - 1) * 120 * ((G t).re * dyK J t) := by
      funext t; rw [hKdef]; ring
    rw [e, integral_const_mul, hGdy_e, hlm]
    have h1 : ∑ j ∈ Finset.range (J + 1),
        ∫ t : ℝ, (G t).re * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)) ≤
        ∑ _j ∈ Finset.range (J + 1), Real.pi * (64 * (Lq + Jr)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [(hGscale j hj).2]
      exact mul_le_mul_of_nonneg_left (hHscale j hj) hπ.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcard] at h1
    calc η * 120 * ∑ j ∈ Finset.range (J + 1),
          ∫ t : ℝ, (G t).re * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))
        ≤ η * 120 * (Jr * (Real.pi * (64 * (Lq + Jr)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η * (120 * (Jr * (Real.pi * (64 * (Lq + Jr))))) := by ring
  -- the Poisson integrals of `ℓ`
  have hℓscale : ∀ j ∈ Finset.range (J + 1),
      Integrable (fun t : ℝ => ℓ t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))) ∧
        ∫ t : ℝ, ℓ t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)) ≤
          22397500 * ((4 * Real.pi + |c₁|) * (Lq + Jr)) := by
    intro j hj
    have hjJ : j ≤ J := by have := Finset.mem_range.mp hj; omega
    have hA : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    obtain ⟨hi, hle⟩ := log_poisson_scaled (a := (2 : ℝ) ^ j) (c := 50 * q) hA1 (by linarith)
    have e : (fun t : ℝ => ℓ t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))) =
        fun t : ℝ => 22397500 * (Real.log (50 * q * (|t| + 4)) *
          ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))) := by
      funext t; rw [hℓdef]; ring
    rw [e]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← hc₁] at hle
    have h1 : Real.log (50 * q) ≤ Lq := by
      rw [hLq]; exact Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log ((2 : ℝ) ^ j + 4) ≤ 4 + J := by
      have h3 : (2 : ℝ) ^ j + 4 ≤ 5 * (2 : ℝ) ^ J := by linarith
      have h4 := Real.log_le_log (by positivity) h3
      have e : Real.log (5 * (2 : ℝ) ^ J) = Real.log 5 + Real.log ((2 : ℝ) ^ J) :=
        Real.log_mul (by norm_num) (by positivity)
      have h5 : Real.log 5 ≤ 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have h6 : Real.pi * (Real.log (50 * q) + Real.log ((2 : ℝ) ^ j + 4)) ≤
        Real.pi * (Lq + 4 + J) := mul_le_mul_of_nonneg_left (by linarith) hπ.le
    have h7 : c₁ ≤ |c₁| * (Lq+Jr) := by nlinarith [le_abs_self c₁, abs_nonneg c₁, mul_nonneg (abs_nonneg c₁) (show 0 ≤ Lq+Jr-1 by linarith)]
    have h8 : Real.pi * (Lq + 4 + J) ≤ (4 * Real.pi) * (Lq+Jr) := by
      have h9 : Lq+4+J ≤ 4*(Lq+Jr) := by rw [hJr]; linarith
      nlinarith [mul_le_mul_of_nonneg_left h9 hπ.le]
    linarith
  obtain ⟨hℓdy_i, hℓdy_e⟩ := integral_mul_dyK (f := ℓ) J (fun j hj => (hℓscale j hj).1)
  have hℓK : Integrable (fun t : ℝ => ℓ t * K t) := by
    refine (hℓdy_i.const_mul ((lam - 1) * 120)).congr (Eventually.of_forall fun t => ?_)
    rw [hKdef]
    simp only []
    ring
  have hℓKint : ∫ t : ℝ, ℓ t * K t ≤
      η * (120 * (Jr * (22397500 * ((4 * Real.pi + |c₁|) * (Lq + Jr))))) := by
    have e : (fun t : ℝ => ℓ t * K t) = fun t : ℝ => (lam - 1) * 120 * (ℓ t * dyK J t) := by
      funext t; rw [hKdef]; ring
    rw [e, integral_const_mul, hℓdy_e, hlm]
    have h1 : ∑ j ∈ Finset.range (J + 1),
        ∫ t : ℝ, ℓ t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2)) ≤
        ∑ _j ∈ Finset.range (J + 1), 22397500 * ((4 * Real.pi + |c₁|) * (Lq + Jr)) :=
      Finset.sum_le_sum fun j hj => (hℓscale j hj).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcard] at h1
    calc η * 120 * ∑ j ∈ Finset.range (J + 1),
          ∫ t : ℝ, ℓ t * ((2 : ℝ) ^ j / (((2 : ℝ) ^ j) ^ 2 + t ^ 2))
        ≤ η * 120 * (Jr * (22397500 * ((4 * Real.pi + |c₁|) * (Lq + Jr)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η * (120 * (Jr * (22397500 * ((4 * Real.pi + |c₁|) * (Lq + Jr))))) := by ring
  -- the reflected integral
  obtain ⟨hRi, hRb⟩ := reflected_integral_bound_L hσ hσ' hy.le hlam1 hlam2 hB0 hHd hHg hKb hKi
  -- the Mellin representation of the ramp sums
  obtain ⟨hFint, hYeq⟩ := GRH.nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free χ hχ
    (1 / 2) σ (by norm_num) hσ (by linarith) (fun z hz => hGRH q χ z hz (fun h => hχ h.1))
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℂ, F = fun t : ℝ =>
      -logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I - 1)) := ⟨_, rfl⟩
  have hFint' : Integrable F := by rw [hFdef]; exact hFint
  have hYeq' : ∀ y' : ℝ, 1 < y' → rampC χ y' + (y' : ℂ) *
      (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, (y' : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t := by
    intro y' hy'
    rw [hFdef]
    exact hYeq y' hy'
  have hpt : ∀ y' : ℝ, 0 < y' → ∀ t : ℝ, (y' : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t =
      -(G t * (cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log y' : ℂ)) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I - 1)))) := by
    intro y' hy' t
    rw [cpow_eq_exp hy', hFdef, hGdef, hHdef]
    simp only []
    ring
  have hly0 : 0 < lam * y := by positivity
  have hint1 := integrable_cpow_mul hFint' (σ := σ) hy0
  have hint2 := integrable_cpow_mul hFint' (σ := σ) hly0
  have hptD : ∀ t : ℝ, ((lam * y : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t -
      (lam : ℂ) * ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t) =
      -(cexp ((σ : ℂ) * (Real.log y : ℂ)) * (G t * m t)) := by
    intro t
    have e1 : cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log (lam * y) : ℂ)) =
        cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log lam : ℂ)) *
          cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)) := by
      rw [Real.log_mul hlam0.ne' hy0.ne', Complex.ofReal_add, mul_add, Complex.exp_add]
    have e2 : cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log y : ℂ)) =
        cexp ((σ : ℂ) * (Real.log y : ℂ)) * cexp ((t : ℂ) * I * (Real.log y : ℂ)) := by
      rw [add_mul, Complex.exp_add]
    rw [hpt (lam * y) hly0 t, hpt y hy0 t, e1, e2, hmdef]
    simp only []
    unfold kapL
    ring
  have hI : (∫ t : ℝ, ((lam * y : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t) -
      (lam : ℂ) * (∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t) =
      -(cexp ((σ : ℂ) * (Real.log y : ℂ)) * ∫ t : ℝ, G t * m t) := by
    have hsub : ∫ t : ℝ, (((lam * y : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t -
        (lam : ℂ) * ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t)) =
        (∫ t : ℝ, ((lam * y : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t) -
          (lam : ℂ) * (∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t) := by
      rw [integral_sub hint2 (hint1.const_mul (lam : ℂ)), integral_const_mul]
    have hcongr : ∫ t : ℝ, (((lam * y : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t -
        (lam : ℂ) * ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * F t)) =
        ∫ t : ℝ, -(cexp ((σ : ℂ) * (Real.log y : ℂ)) * (G t * m t)) :=
      integral_congr_ae (Eventually.of_forall hptD)
    rw [← hsub, hcongr, integral_neg, integral_const_mul]
  have hD : rampC χ (lam * y) - (lam : ℂ) * rampC χ y =
      -(1 / (2 * (Real.pi : ℂ))) * (cexp ((σ : ℂ) * (Real.log y : ℂ)) * ∫ t : ℝ, G t * m t) := by
    have h2 := hYeq' (lam * y) (by nlinarith)
    have h1 := hYeq' y hy
    have hcast : ((lam * y : ℝ) : ℂ) = (lam : ℂ) * (y : ℂ) := Complex.ofReal_mul lam y
    linear_combination h2 - (lam : ℂ) * h1 + (1 / (2 * (Real.pi : ℂ))) * hI -
      (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1) * hcast
  have hnormD : ‖rampC χ (lam * y) - (lam : ℂ) * rampC χ y‖ =
      1 / (2 * Real.pi) * (Real.exp (σ * Real.log y) * ‖∫ t : ℝ, G t * m t‖) := by
    have h1 : ‖cexp ((σ : ℂ) * (Real.log y : ℂ))‖ = Real.exp (σ * Real.log y) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.ofReal_re]
    have h2 : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_two_c, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hπ]
    rw [hD, norm_mul, norm_neg, norm_mul, h1, h2]
  -- integrability for the positivity argument
  have hGm : Integrable (fun t : ℝ => G t * m t) := by
    have hf : Continuous (fun t : ℝ => -(cexp ((t : ℂ) * I * (Real.log y : ℂ)) *
        (cexp (((σ : ℂ) + (t : ℂ) * I) * (Real.log lam : ℂ)) - (lam : ℂ)))) := by fun_prop
    have h := hFint'.bdd_mul (c := 4) hf.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [norm_neg, norm_mul, norm_exp_I_mul, one_mul]
      exact (norm_exp_log_sub_le hlam1 hlam2 (by rw [re_line]; linarith)).1)
    refine h.congr (Eventually.of_forall fun t => ?_)
    rw [hFdef, hGdef, hmdef, hHdef]
    simp only []
    unfold kapL
    ring
  have hGc : Integrable (fun t : ℝ => G t * (starRingEnd ℂ) (m t)) := by
    refine hRi.congr (Eventually.of_forall fun t => ?_)
    simp only []
    rw [hmconj t, hGdef]
  have hmain := pos_trick_K hpos hℓ0 hmb hGm hGc hGK hℓK
  have hCc : ‖∫ t : ℝ, G t * (starRingEnd ℂ) (m t)‖ ≤
      64 * (Lq+Jr) * (η * (120 * (Jr * Real.pi))) := by
    have e : (fun t : ℝ => G t * (starRingEnd ℂ) (m t)) = fun t : ℝ =>
        H ((σ : ℂ) + (t : ℂ) * I) *
          (cexp (-((t : ℂ) * I) * (Real.log y : ℂ)) * kapL lam ((σ : ℂ) - (t : ℂ) * I)) := by
      funext t; rw [hmconj t, hGdef]
    rw [e]
    have h1 := hval (2 * (σ : ℂ)) (by simp; linarith)
    have hn : ‖2 * (σ : ℂ)‖ = 2 * σ := by
      rw [norm_mul, norm_two_c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hn] at h1
    have h2 : Real.log (8 * q * (2 * σ + 5)) ≤ Lq := by
      rw [hLq]; exact Real.log_le_log (by positivity) (by nlinarith)
    have h3 : ‖H (2 * (σ : ℂ))‖ ≤ 64 * (Lq+Jr) := by
      calc ‖H (2 * (σ : ℂ))‖ ≤ 64 * Real.log (8 * q * (2 * σ + 5)) := h1
        _ ≤ 64 * Lq := by linarith
        _ ≤ 64 * (Lq+Jr) := by linarith
    have hK0 : 0 ≤ ∫ t : ℝ, K t := by rw [hKint]; positivity
    calc _ ≤ ‖H (2 * (σ : ℂ))‖ * ∫ t : ℝ, K t := hRb
      _ ≤ 64 * (Lq+Jr) * ∫ t : ℝ, K t := mul_le_mul_of_nonneg_right h3 hK0
      _ = 64 * (Lq+Jr) * (η * (120 * (Jr * Real.pi))) := by rw [hKint]
  have hJbound : ‖∫ t : ℝ, G t * m t‖ ≤ CJ * (η * Jr * (Lq+Jr)) := by
    calc ‖∫ t : ℝ, G t * m t‖
        ≤ 2 * ((∫ t : ℝ, (G t).re * K t) + 2 * ∫ t : ℝ, ℓ t * K t) +
            ‖∫ t : ℝ, G t * (starRingEnd ℂ) (m t)‖ := hmain
      _ ≤ 2 * (η * (120 * (Jr * (Real.pi * (64 * (Lq + Jr))))) +
            2 * (η * (120 * (Jr * (22397500 * ((4 * Real.pi + |c₁|) * (Lq + Jr))))))) +
            64 * (Lq+Jr) * (η * (120 * (Jr * Real.pi))) := by linarith
      _ = CJ * (η * Jr * (Lq+Jr)) := by rw [hCJ]; ring
  rw [hnormD]
  have hsq : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hE0 : 0 < Real.exp (σ * Real.log y) := Real.exp_pos _
  calc 1 / (2 * Real.pi) * (Real.exp (σ * Real.log y) * ‖∫ t : ℝ, G t * m t‖)
      ≤ 1 / (2 * Real.pi) * (2 * Real.sqrt y * (CJ * (η * Jr * (Lq+Jr)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hyσ hJbound (norm_nonneg _) (by positivity)
    _ = CJ / Real.pi * η * Real.sqrt y * Jr * (Lq+Jr) := by field_simp

end NearCubicRamp

theorem _root_.P2MRelease.sol_NearCubicPrimality_uniform_character_ramp_count (hGRH : NearCubicPrimality.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (J : ℕ) (y : ℝ), 1 < y →
      let ramp (z : ℝ) : ℂ := ∑ n ∈ Finset.range (⌊z⌋₊+1),
        ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod q)*((max (z/(n:ℝ)-1) 0:ℝ):ℂ)
      ‖ramp ((1+((2:ℝ)^J)⁻¹)*y) - ((1+((2:ℝ)^J)⁻¹:ℝ):ℂ)*ramp y‖ ≤
        C*((2:ℝ)^J)⁻¹*Real.sqrt y*((J:ℝ)+1)*(Real.log (56*q)+((J:ℝ)+1)) := by
  exact NearCubicRamp.uniformRamp hGRH
