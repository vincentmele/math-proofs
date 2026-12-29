/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GRH.nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free`, Prove2Me theorem d79e18ee-fc32-4c3c-bf2e-8f5561a90c14
  https://prove2.me/theorems/d79e18ee-fc32-4c3c-bf2e-8f5561a90c14
Submission bfa5d620-a662-4b4c-8d9f-a1649986ea24 by Yi,
  submitted 2026-11-21 18:02 UTC, accepted 2026-11-21 18:03 UTC.
Statement by GeorgeCoote, published 2026-11-21 17:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-11-21 18:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free`;
  51 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_SWPort_Davenport_logDeriv_LFunction_partial_fraction
import Theorems.Thm_Zeta23_Analytic_residueTheorem_finset

import Mathlib
import Theorems.Thm_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior
import Theorems.Thm_Davenport_norm_LFunction_le_of_re_pos
import Theorems.Thm_DirichletLFunctions_LFunction_center_lower

noncomputable section
open Complex Metric
namespace MasulloDirichletEndpoint

private theorem native_mellin_strip_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (α σ : ℝ) (hα : 0 < α) (hασ : α < σ) (hσ : σ < 1)
    (hz : ∀ z : ℂ, α < z.re → χ.LFunction z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, σ ≤ z.re → z.re ≤ 3 →
      ‖logDeriv χ.LFunction z‖ ≤ C * (1+|z.im|)^((1:ℝ)/2) := by
  let δ := (σ-α)/2
  let R := 3-σ+δ
  let A := 24*(q:ℝ)/α
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : R < 3 := by dsimp [R,δ]; linarith
  refine ⟨(48 * Real.sqrt A)/δ^2, by positivity, ?_⟩
  intro z hs hz3
  let c : ℂ := 3 + (z.im:ℂ)*I
  have hcr : c.re = 3 := by simp [c]
  have hsub : z-c = ((z.re-3 : ℝ):ℂ) := by
    apply Complex.ext <;> simp [c]
  have hdist : ‖z-c‖ = 3-z.re := by
    rw [hsub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : z.re-3 ≤ 0)]; ring
  have hρ : ‖z-c‖ < R := by rw [hdist]; dsimp [R]; linarith
  have hwRe (w : ℂ) (hw : w ∈ ball c R) : α < w.re := by
    have h1 := Complex.abs_re_le_norm (w-c)
    have h2 : ‖w-c‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    rw [Complex.sub_re,hcr] at h1
    dsimp [R,δ] at h2
    linarith [(abs_le.mp h1).1]
  let X := 1+|z.im|
  have hX : 0 < X := by dsimp [X]; positivity
  let M := 2*Real.sqrt (A*X)
  have hM : 0 < M := by dsimp [M]; positivity
  have hf : Differentiable ℂ χ.LFunction := fun w => χ.differentiableAt_LFunction w (.inr hχ)
  have hbound (w : ℂ) (hw : w ∈ ball c R) :
      Real.log ‖χ.LFunction w‖ - Real.log ‖χ.LFunction c‖ ≤ M := by
    have hwr := hwRe w hw
    have hwN : ‖w-c‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hcN : ‖c‖ ≤ 3+|z.im| := by
      simpa [c,norm_mul,Complex.norm_real,Real.norm_eq_abs] using
        (norm_add_le (3:ℂ) ((z.im:ℂ)*I))
    have hwb : ‖w‖ ≤ 6*X := by
      have hx := norm_add_le (w-c) c
      rw [sub_add_cancel] at hx
      dsimp [X]; linarith [abs_nonneg z.im]
    have hLC := DirichletLFunctions.LFunction_center_lower χ (s := c) (by rw [hcr]; norm_num)
    have hLW := Davenport.norm_LFunction_le_of_re_pos q χ hχ w (hα.trans hwr)
    have hLW0 : 0 < ‖χ.LFunction w‖ := norm_pos_iff.mpr (hz w hwr)
    have hLC0 : 0 < ‖χ.LFunction c‖ := by linarith
    have hrat : ‖χ.LFunction w‖ / ‖χ.LFunction c‖ ≤ A*X := by
      apply (div_le_iff₀ hLC0).2
      calc
        ‖χ.LFunction w‖ ≤ ‖w‖ * q / w.re := hLW
        _ ≤ (6*X) * q / α := by gcongr <;> linarith
        _ = A*X*(1/4) := by dsimp [A]; ring
        _ ≤ A*X*‖χ.LFunction c‖ := by gcongr
    rw [← Real.log_div hLW0.ne' hLC0.ne']
    apply (Real.log_le_log (div_pos hLW0 hLC0) hrat).trans
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (mul_pos hA hX))
    rw [Real.log_sqrt (mul_pos hA hX).le] at h1
    dsimp only [M]; linarith
  have hmain := ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior hM hρ
    hf.differentiableOn (fun w hw => hz w (hwRe w hw)) hbound
  have hgap : δ ≤ R - ‖z-c‖ := by rw [hdist]; dsimp [R]; linarith
  have htop : R + ‖z-c‖ ≤ 6 := by rw [hdist]; linarith
  calc
    ‖logDeriv χ.LFunction z‖ ≤ 4*M*(R+‖z-c‖)/(R-‖z-c‖)^2 := hmain
    _ ≤ 4*M*6/δ^2 := by gcongr
    _ = 48 * Real.sqrt A / δ^2 * (1+|z.im|)^((1:ℝ)/2) := by
      dsimp only [M]
      rw [Real.sqrt_mul hA.le,Real.sqrt_eq_rpow X]
      dsimp only [X]; ring
end MasulloDirichletEndpoint
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Complex Set Finset Filter Topology Metric MeasureTheory
open scoped Interval Classical

noncomputable section

namespace MasulloDirichletEndpoint
private def quadraticWeight (t : ℝ) : ℝ := (1+|t|)^(-2:ℝ)

private theorem quadraticWeight_nonneg (t : ℝ) : 0 ≤ quadraticWeight t := by
  unfold quadraticWeight
  positivity

private def weightedLogDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ := quadraticWeight z.im * ‖logDeriv f z‖

private theorem weightedLogDeriv_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ weightedLogDeriv f z :=
  mul_nonneg (quadraticWeight_nonneg _) (norm_nonneg _)

private def point (r t : ℝ) : ℂ := ⟨r,t⟩

@[simp] private theorem point_re (r t : ℝ) : (point r t).re = r := rfl
@[simp] private theorem point_im (r t : ℝ) : (point r t).im = t := rfl

private theorem point_eq (r t : ℝ) : point r t = (r:ℂ)+(t:ℂ)*I := by
  apply Complex.ext <;> simp

private def rampWeight (y : ℝ) (z : ℂ) : ℂ := -(y:ℂ)^z/(z*(z-1))

private def rampIntegrand (f : ℂ → ℂ) (y : ℝ) (z : ℂ) : ℂ := rampWeight y z * logDeriv f z

private def rampResidue (f : ℂ → ℂ) (y : ℝ) (z : ℂ) : ℂ :=
  if z = 1 then -(y:ℂ)*logDeriv f 1
  else (analyticOrderNatAt f z:ℂ)*rampWeight y z

private theorem analytic_rampWeight {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    AnalyticAt ℂ (rampWeight y) z := by
  let : NeZero (y:ℂ) := ⟨by exact_mod_cast hy.ne'⟩
  have h : AnalyticAt ℂ (fun w : ℂ => (y:ℂ)^w) z :=
    (differentiable_const_cpow_of_neZero (y:ℂ)).analyticAt z
  exact h.neg.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero hz (sub_ne_zero.mpr hz1))

private theorem analytic_logDeriv_at {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) :
    AnalyticAt ℂ (logDeriv f) z :=
  (hf.analyticAt z).deriv.div (hf.analyticAt z) hz

private theorem residue_at_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf1 : f 1 ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    ((rampIntegrand f y) - fun s => rampResidue f y 1/(s-1)) =O[𝓝[≠] (1:ℂ)] (1:ℂ → ℂ) := by
  let W (s : ℂ) := -(y:ℂ)^s * logDeriv f s / s
  let : NeZero (y:ℂ) := ⟨by exact_mod_cast hy.ne'⟩
  have hP : AnalyticAt ℂ (fun s : ℂ => (y:ℂ)^s) 1 :=
    (differentiable_const_cpow_of_neZero (y:ℂ)).analyticAt _
  have hA : AnalyticAt ℂ W 1 :=
    (hP.neg.mul (analytic_logDeriv_at hf hf1)).div analyticAt_id one_ne_zero
  have hSlope := hA.differentiableAt.hasDerivAt.tendsto_slope
  apply (hSlope.isBigO_one ℂ).congr'
  · apply Eventually.of_forall
    intro s
    rw [slope_def_field]
    change (W s-W 1)/(s-1) = rampWeight y s*logDeriv f s-rampResidue f y 1/(s-1)
    rw [show rampResidue f y 1 = -(y:ℂ)*logDeriv f 1 by simp [rampResidue] ]
    dsimp only [W,rampWeight]
    rw [Complex.cpow_one,div_one,sub_div,div_div]
    ring
  · exact EventuallyEq.rfl

private theorem rectangle_mem_nhds {a b T : ℝ} {z : ℂ}
    (hl : a < z.re) (hr : z.re < b) (hlo : -T < z.im) (hup : z.im < T) :
    Rectangle (point a (-T)) (point b T) ∈ 𝓝 z := by
  change {w : ℂ | w.re ∈ uIcc a b ∧ w.im ∈ uIcc (-T) T} ∈ 𝓝 z
  rw [uIcc_of_le (hl.le.trans hr.le),uIcc_of_le (hlo.le.trans hup.le)]
  exact Filter.inter_mem (Complex.continuous_re.continuousAt (Icc_mem_nhds hl hr))
    (Complex.continuous_im.continuousAt (Icc_mem_nhds hlo hup))

end MasulloDirichletEndpoint

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Complex Set Finset ArithmeticFunction MeasureTheory Filter Topology
open scoped FourierTransform

noncomputable section

namespace MasulloDirichletEndpoint

/-- The inverse Laplace integral on a fixed vertical line, in the
normalization with angular frequency and a `1/(2π)` prefactor. -/
private theorem vertical_laplace_inversion (g : ℝ → ℂ) (F : ℂ → ℂ) (c : ℝ)
    (hg : IntegrableOn (fun u : ℝ => g u*Complex.exp (-(c:ℂ)*(u:ℂ))) (Ioi 0))
    (hF : ∀ v : ℝ, F ((c:ℂ)+(v:ℂ)*I) =
      ∫ u in Ioi (0:ℝ), g u*Complex.exp (-((c:ℂ)+(v:ℂ)*I)*(u:ℂ)))
    (hi : Integrable (fun v : ℝ => F ((c:ℂ)+(v:ℂ)*I)))
    (u : ℝ) (hu : 0 < u) (hc : ContinuousAt g u) :
    (1/(2*(Real.pi:ℂ)))*(∫ v : ℝ, Complex.exp (((c:ℂ)+(v:ℂ)*I)*(u:ℂ))*F ((c:ℂ)+(v:ℂ)*I)) = g u := by
  let p (x : ℝ) : ℂ := g x * Complex.exp (-(c:ℂ)*(x:ℂ))
  let f : ℝ → ℂ := (Ioi (0:ℝ)).indicator p
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hcont : ContinuousAt f u := by
    have hp : ContinuousAt p u := hc.mul (by fun_prop)
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact indicator_of_mem ht p
  let k : ℝ := 2*Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have hFourier (v : ℝ) : 𝓕 f v = F ((c:ℂ)+((k*v:ℝ):ℂ)*I) := by
    rw [Real.fourier_real_eq_integral_exp_smul,hF]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Ioi (0:ℝ)
    · simp only [f, p, indicator_of_mem ht, smul_eq_mul]
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      dsimp [k]
      push_cast
      ring
    · simp [f,indicator_of_notMem ht]
  have hfi : Integrable (𝓕 f) := by
    rw [funext hFourier]
    exact hi.comp_mul_left' hk.ne'
  have hInv := hf.fourierInv_fourier_eq hfi hcont
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hInv
  let Fangle (v : ℝ) : ℂ := Complex.exp (((v:ℂ)*I)*(u:ℂ))*F ((c:ℂ)+(v:ℂ)*I)
  have hEq (v : ℝ) : Complex.exp (↑(-2*Real.pi*v*(-u))*I) • (𝓕 f v) = Fangle (k*v) := by
    rw [hFourier]
    simp only [Fangle,smul_eq_mul]
    congr 2
    dsimp [k]
    push_cast
    ring
  simp_rw [hEq] at hInv
  rw [Measure.integral_comp_mul_left Fangle k, abs_of_pos (inv_pos.mpr hk)] at hInv
  dsimp only [f] at hInv
  rw [indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu)] at hInv
  have hL : (fun v : ℝ => Complex.exp (((c:ℂ)+(v:ℂ)*I)*(u:ℂ))*F ((c:ℂ)+(v:ℂ)*I)) =
      fun v : ℝ => Complex.exp ((c:ℂ)*(u:ℂ))*Fangle v := by
    funext v
    rw [add_mul,Complex.exp_add]
    simp only [Fangle,mul_assoc]
  rw [hL,integral_const_mul]
  have hE : Complex.exp ((c:ℂ)*(u:ℂ))*(k⁻¹ • ∫ v : ℝ, Fangle v) = g u := by
    rw [hInv]
    dsimp only [p]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  simpa only [k, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    one_div, mul_left_comm] using hE

private noncomputable def arithmeticRampWeight (n : ℕ) (x : ℝ) : ℝ := max (x/(n:ℝ)-1) 0

private theorem arithmeticRampWeight_zero_off_range {n : ℕ} {x : ℝ} (h : n ∉ Finset.range (⌊x⌋₊+1)) :
    arithmeticRampWeight n x = 0 := by
  have hn : ⌊x⌋₊+1 ≤ n := by simpa using h
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx : x ≤ (n:ℝ) := (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hn)
  unfold arithmeticRampWeight
  exact max_eq_right (sub_nonpos.mpr ((div_le_one hn₀).mpr hx))

private theorem vonMangoldt_le_nat (n : ℕ) : vonMangoldt n ≤ (n:ℝ) :=
  vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))

private noncomputable def rampLaplaceTerm (n : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  (arithmeticRampWeight n (Real.exp u) : ℂ) * Complex.exp (-s*(u:ℂ))

private theorem rampLaplaceTerm_zero (s : ℂ) : rampLaplaceTerm 0 s = 0 := by
  funext u
  simp [rampLaplaceTerm, arithmeticRampWeight]

private theorem rampLaplaceTerm_integrable {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (rampLaplaceTerm n s) (Ioi 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [rampLaplaceTerm_zero]
    exact integrable_zero ℝ ℂ ((volume : Measure ℝ).restrict (Ioi 0))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hdec : 1-s.re < 0 := by linarith
  have hi := (integrableOn_exp_mul_Ioi hdec 0).const_mul ((n:ℝ)⁻¹)
  have hmeas : Measurable (rampLaplaceTerm n s) := by unfold rampLaplaceTerm arithmeticRampWeight; fun_prop
  refine hi.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have he : (-s*(u:ℂ)).re = -s.re*u := by simp [Complex.mul_re]
  have hle : arithmeticRampWeight n (Real.exp u) ≤ Real.exp u/(n:ℝ) :=
    max_le (by linarith) (by positivity)
  have hh : 0 ≤ arithmeticRampWeight n (Real.exp u) := le_max_right _ _
  change ‖rampLaplaceTerm n s u‖ ≤ (n:ℝ)⁻¹*Real.exp ((1-s.re)*u)
  rw [rampLaplaceTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh, Complex.norm_exp, he]
  calc
    _ ≤ (Real.exp u/(n:ℝ)) * Real.exp (-s.re*u) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = (n:ℝ)⁻¹*(Real.exp u*Real.exp (-s.re*u)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private theorem rampLaplaceTerm_integral {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Ioi (0:ℝ), rampLaplaceTerm n s u) = (n:ℂ)^(-s)/(s*(s-1)) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn₁ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let l := Real.log (n:ℝ)
  have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast hn)
  have hr : (-(s-1)).re < 0 := by simp [Complex.sub_re]; linarith
  have hr' : (-s).re < 0 := by simp; linarith
  let F (u : ℝ) := (n:ℂ)⁻¹*Complex.exp (-(s-1)*(u:ℂ))-Complex.exp (-s*(u:ℂ))
  have he : rampLaplaceTerm n s = (Ioi l).indicator F := by
    funext u
    by_cases hu : u ∈ Ioi l
    · have hx : (n:ℝ) < Real.exp u := by
        simpa [l, Real.exp_log hn₀] using Real.exp_lt_exp.mpr hu
      have hw : 0 ≤ Real.exp u/(n:ℝ)-1 := sub_nonneg.mpr ((one_le_div hn₀).mpr hx.le)
      rw [indicator_of_mem hu, rampLaplaceTerm, arithmeticRampWeight, max_eq_left hw]
      push_cast
      have h : Complex.exp (-(s-1)*(u:ℂ)) = Complex.exp (u:ℂ)*Complex.exp (-s*(u:ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      dsimp [F]
      rw [h]
      ring
    · have hx : Real.exp u ≤ (n:ℝ) := by
        have h : u ≤ l := le_of_not_gt hu
        simpa [l, Real.exp_log hn₀] using Real.exp_le_exp.mpr h
      rw [indicator_of_notMem hu, rampLaplaceTerm, arithmeticRampWeight,
        max_eq_right (sub_nonpos.mpr ((div_le_one hn₀).mpr hx)), Complex.ofReal_zero, zero_mul]
  have hs₀ : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hs₁ : s-1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hl)]
  dsimp [F]
  rw [integral_sub ((integrableOn_exp_mul_complex_Ioi hr l).const_mul _)
    (integrableOn_exp_mul_complex_Ioi hr' l), integral_const_mul,
    integral_exp_mul_complex_Ioi hr, integral_exp_mul_complex_Ioi hr']
  have hcp : Complex.exp (-s*(l:ℂ)) = (n:ℂ)^(-s) := by
    rw [Complex.cpow_def_of_ne_zero hn₁, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn₀.le]
    dsimp [l]
    rw [mul_comm]
  have hex : Complex.exp (-(s-1)*(l:ℂ)) = Complex.exp (-s*(l:ℂ))*(n:ℂ) := by
    rw [show -(s-1)*(l:ℂ) = -s*(l:ℂ)+(l:ℂ) by ring, Complex.exp_add,
      ← Complex.ofReal_exp, show Real.exp l = (n:ℝ) by exact Real.exp_log hn₀,
      Complex.ofReal_natCast]
  rw [hex,hcp]
  field_simp [hs₀,hs₁,hn₁]
  ring

private theorem norm_rampLaplaceTerm_eq_real_cast (n : ℕ) (s : ℂ) (u : ℝ) :
    (‖rampLaplaceTerm n s u‖:ℂ) = rampLaplaceTerm n ((s.re:ℝ):ℂ) u := by
  have hre : (-s*(u:ℂ)).re = -s.re*u := by simp [Complex.mul_re]
  have h : 0 ≤ arithmeticRampWeight n (Real.exp u) := le_max_right _ _
  simp only [rampLaplaceTerm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h, Complex.norm_exp, hre]
  push_cast
  rfl

private theorem rampLaplaceTerm_integral_norm {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Ioi (0:ℝ), ‖rampLaplaceTerm n s u‖) =
      (n:ℝ)^(-s.re)/(s.re*(s.re-1)) := by
  apply Complex.ofReal_injective
  have hnorm : ((∫ u in Ioi (0:ℝ), ‖rampLaplaceTerm n s u‖ : ℝ) : ℂ) =
      ∫ u in Ioi (0:ℝ), rampLaplaceTerm n ((s.re:ℝ):ℂ) u := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u _ => norm_rampLaplaceTerm_eq_real_cast n s u)
  rw [hnorm, rampLaplaceTerm_integral hn (by simpa : 1 < ((s.re:ℝ):ℂ).re)]
  push_cast
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rfl

private noncomputable def weightedRampTerm (n : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  (vonMangoldt n : ℂ) * rampLaplaceTerm n s u

private theorem weightedRampTerm_integrable {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (weightedRampTerm n s) (Ioi 0) := (rampLaplaceTerm_integrable hs n).const_mul _

private theorem summable_weightedRamp_integral_norm {s : ℂ} (hs : 2 < s.re) :
    Summable (fun n : ℕ => ∫ u in Ioi (0:ℝ), ‖weightedRampTerm n s u‖) := by
  let D : ℝ := s.re*(s.re-1)
  have hσ : 1 < s.re := by linarith
  have hD : 0 < D := mul_pos (by linarith) (sub_pos.mpr hσ)
  have hsum : Summable (fun n : ℕ => ((n:ℝ)^(s.re-1))⁻¹ / D) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re-1)).div_const _
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) hsum
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weightedRampTerm, div_nonneg, inv_nonneg, Real.rpow_nonneg, hD.le]
  · rw [show (fun u => ‖weightedRampTerm n s u‖) =
        (fun u => vonMangoldt n * ‖rampLaplaceTerm n s u‖) by
      funext u
      rw [weightedRampTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg] ]
    rw [integral_const_mul, rampLaplaceTerm_integral_norm (Nat.pos_of_ne_zero hn) hσ]
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have h : (n:ℝ)*(n:ℝ)^(-s.re) = ((n:ℝ)^(s.re-1))⁻¹ := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn₀, ← Real.rpow_neg hn₀.le]
      congr 1
      ring
    calc
      _ ≤ (n:ℝ)*((n:ℝ)^(-s.re)/D) :=
        mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (by positivity)
      _ = _ := by rw [← mul_div_assoc, h]

private theorem weightedRampTerm_integral {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (∫ u in Ioi (0:ℝ), weightedRampTerm n s u) =
      LSeries.term (fun k => (vonMangoldt k:ℂ)) s n/(s*(s-1)) := by
  by_cases hn : n = 0
  · simp [hn, weightedRampTerm]
  · unfold weightedRampTerm
    rw [integral_const_mul, rampLaplaceTerm_integral (Nat.pos_of_ne_zero hn) hs,
      LSeries.term_of_ne_zero hn, Complex.cpow_neg]
    ring

private def complexPrimeRamp (a : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ range (⌊y⌋₊+1), (vonMangoldt n:ℂ) * a n * (arithmeticRampWeight n y:ℂ)

private theorem complexPrimeRamp_growth (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    ‖complexPrimeRamp a y‖ ≤ 2*y^2 := by
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hterm (n : ℕ) : vonMangoldt n * arithmeticRampWeight n y ≤ y := by
    by_cases hn : n = 0
    · subst n
      simpa using hy₀
    · have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hnon : 0 ≤ y/(n:ℝ) := div_nonneg hy₀ hn₀.le
      have hl : arithmeticRampWeight n y ≤ y/(n:ℝ) := max_le (by linarith) hnon
      calc
        _ ≤ (n:ℝ)*(y/(n:ℝ)) :=
          mul_le_mul (vonMangoldt_le_nat n) hl (le_max_right _ _) hn₀.le
        _ = y := by field_simp
  have hf : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le hy₀
  unfold complexPrimeRamp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ range (⌊y⌋₊+1), y := by
      apply sum_le_sum
      intro n _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg,
        Real.norm_of_nonneg (show 0 ≤ arithmeticRampWeight n y from le_max_right _ _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right vonMangoldt_nonneg (ha n)) (le_max_right _ _)).trans (hterm n)
    _ = ((⌊y⌋₊:ℝ)+1)*y := by simp [Nat.cast_add]
    _ ≤ (y+1)*y := mul_le_mul_of_nonneg_right (add_le_add hf le_rfl) hy₀
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) hy₀]

private theorem complexPrimeRamp_laplace (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {s : ℂ} (hs : 2 < s.re) :
    (∫ u in Ioi (0:ℝ), complexPrimeRamp a (Real.exp u)*Complex.exp (-s*(u:ℂ))) =
      LSeries (fun n => (vonMangoldt n:ℂ) * a n) s/(s*(s-1)) := by
  have hσ : 1 < s.re := by linarith
  let H (n : ℕ) (u : ℝ) : ℂ := a n*weightedRampTerm n s u
  have hi (n : ℕ) : IntegrableOn (H n) (Ioi (0:ℝ)) :=
    (weightedRampTerm_integrable hσ n).const_mul _
  have hNorm (n : ℕ) : (∫ u in Ioi (0:ℝ), ‖H n u‖) = ‖a n‖ * ∫ u in Ioi (0:ℝ), ‖weightedRampTerm n s u‖ := by
    simp only [H,norm_mul,integral_const_mul]
  have hsum : Summable fun n => ∫ u in Ioi (0:ℝ), ‖H n u‖ := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) _
      (summable_weightedRamp_integral_norm hs)
    intro n
    rw [hNorm]
    exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) (ha n)
  have hhs := hasSum_integral_of_summable_integral_norm hi hsum
  have hPoint (u : ℝ) : (∑' n, H n u) =
      complexPrimeRamp a (Real.exp u)*Complex.exp (-s*(u:ℂ)) := by
    rw [tsum_eq_sum (s := range (⌊Real.exp u⌋₊+1)) (by
      intro n hn
      dsimp only [H,weightedRampTerm,rampLaplaceTerm]
      rw [arithmeticRampWeight_zero_off_range hn, Complex.ofReal_zero,zero_mul,mul_zero,mul_zero])]
    simp only [complexPrimeRamp, sum_mul]
    apply sum_congr rfl
    intro n _
    dsimp [H,weightedRampTerm,rampLaplaceTerm]
    ring
  have hTerm (n : ℕ) : (∫ u in Ioi (0:ℝ), H n u) =
      LSeries.term (fun n => (vonMangoldt n:ℂ) * a n) s n/(s*(s-1)) := by
    dsimp [H]
    rw [integral_const_mul, weightedRampTerm_integral hσ]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn]
      ring
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun u _ => hPoint u), ← hhs.tsum_eq]
  simp_rw [hTerm]
  rw [tsum_div_const]
  rfl

private theorem complexPrimeRamp_continuous (a : ℕ → ℂ) : Continuous (complexPrimeRamp a) := by
  rw [continuous_iff_continuousAt]
  intro y
  let K := ⌊y+1⌋₊+1
  let P (z : ℝ) : ℂ := ∑ n ∈ range K, (vonMangoldt n:ℂ) * a n * (arithmeticRampWeight n z:ℂ)
  have hP : Continuous P := continuous_finsetSum _ fun n _ => by unfold arithmeticRampWeight; fun_prop
  apply hP.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show y < y+1 by linarith)] with z hz
  unfold complexPrimeRamp P
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.floor_mono (show z ≤ y+1 from hz.le))))
  intro n _ hn
  rw [arithmeticRampWeight_zero_off_range hn,Complex.ofReal_zero,mul_zero]

private theorem complexPrimeRamp_weighted_integrable (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    IntegrableOn (fun u : ℝ => complexPrimeRamp a (Real.exp u)*Complex.exp (-(3:ℂ)*(u:ℂ))) (Ioi 0) := by
  have hf : Continuous (fun u : ℝ => complexPrimeRamp a (Real.exp u)*Complex.exp (-(3:ℂ)*(u:ℂ))) :=
    ((complexPrimeRamp_continuous a).comp Real.continuous_exp).mul (by fun_prop)
  have hin : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    have h := (integrableOn_exp_mul_complex_Ioi (a := (-1:ℂ)) (by norm_num) 0).norm
    change Integrable (fun u : ℝ => Real.exp (-u)) ((volume:Measure ℝ).restrict (Ioi 0))
    simpa [Complex.norm_exp,Complex.mul_re] using h
  apply (hin.const_mul (2:ℝ)).mono' hf.aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have h := complexPrimeRamp_growth a ha (Real.one_le_exp (show 0 ≤ u from hu.le))
  have h₂ : (Real.exp u)^2 = Real.exp (2*u) := by simpa using (Real.exp_nat_mul u 2).symm
  rw [h₂] at h
  rw [norm_mul,Complex.norm_exp]
  have he : (-(3:ℂ)*(u:ℂ)).re = -3*u := by norm_num [Complex.mul_re]
  rw [he]
  calc
    _ ≤ (2*Real.exp (2*u))*Real.exp (-3*u) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2 <;> ring

private theorem norm_dirichlet_logDerivative_le_on_right {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ∑' n : ℕ,
      ‖LSeries.term (fun n => (vonMangoldt n:ℂ)) (2:ℂ) n‖ := by
  let a : ℕ → ℂ := fun n => χ (n:ZMod q) * (vonMangoldt n:ℂ)
  let b : ℕ → ℂ := fun n => (vonMangoldt n:ℂ)
  have hs1 : 1 < s.re := by linarith
  have hL : LSeries a s = -(deriv χ.LFunction s / χ.LFunction s) := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs1, χ.LFunction_eq_LSeries hs1, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hs1
  have hB : LSeriesSummable b (2:ℂ) := LSeriesSummable_vonMangoldt (by norm_num)
  have hA : LSeriesSummable a s := χ.LSeriesSummable_twist_vonMangoldt hs1
  have hPt (n : ℕ) : ‖LSeries.term a s n‖ ≤ ‖LSeries.term b (2:ℂ) n‖ := by
    by_cases h0 : n = 0
    · simp [h0]
    rw [LSeries.term_of_ne_zero h0,LSeries.term_of_ne_zero h0,norm_div,norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0),norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0)]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    refine div_le_div₀ (norm_nonneg _) ?_ (by positivity) ?_
    · simp only [a,b,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    · exact Real.rpow_le_rpow_of_exponent_le hn (by simpa using hs)
  rw [← norm_neg, ← hL]
  exact (norm_tsum_le_tsum_norm hA.norm).trans (hA.norm.tsum_le_tsum hPt hB.norm)

private def unweightedRampTransform (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  -logDeriv f s/(s*(s-1))

private theorem rampIntegrand_eq {f : ℂ → ℂ} (y : ℝ) (z : ℂ) :
    rampIntegrand f y z = (y:ℂ)^z * unweightedRampTransform f z := by
  dsimp [rampIntegrand,rampWeight,unweightedRampTransform]
  ring

private theorem norm_logDeriv_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv χ.LFunction z‖ ≤ M := by
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun j => (vonMangoldt j:ℂ)) (2:ℂ) n‖,
    tsum_nonneg (fun _ => norm_nonneg _),?_⟩
  exact fun z hz => norm_dirichlet_logDerivative_le_on_right χ hz

private theorem right_inverse_ramp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {y : ℝ} (hy : 1 < y) (hI : Integrable (fun t : ℝ => unweightedRampTransform χ.LFunction (point 3 t))) :
    (1/(2*(Real.pi:ℂ)))*(∫ t : ℝ, rampIntegrand χ.LFunction y (point 3 t)) =
      complexPrimeRamp (fun n => χ (n:ZMod q)) y := by
  let a : ℕ → ℂ := fun n => χ (n:ZMod q)
  let F := unweightedRampTransform χ.LFunction
  let g (u : ℝ) := complexPrimeRamp a (Real.exp u)
  have hA : ∀ n, ‖a n‖ ≤ 1 := fun n => χ.norm_le_one _
  have hLap (t : ℝ) : F ((3:ℂ)+(t:ℂ)*I) =
      ∫ u in Ioi (0:ℝ), g u*Complex.exp (-((3:ℂ)+(t:ℂ)*I)*(u:ℂ)) := by
    let w := (3:ℂ)+(t:ℂ)*I
    have hw : w.re = 3 := by simp [w]
    have h2 : 2 < w.re := by rw [hw]; norm_num
    have h1 : 1 < w.re := by linarith
    change F w = ∫ u in Ioi (0:ℝ), complexPrimeRamp a (Real.exp u)*Complex.exp (-w*(u:ℂ))
    rw [complexPrimeRamp_laplace a hA h2]
    have hL : LSeries (fun n => (vonMangoldt n:ℂ)*a n) w = -logDeriv χ.LFunction w := by
      simp only [a,mul_comm (vonMangoldt _ : ℂ)]
      rw [logDeriv,Pi.div_apply,χ.deriv_LFunction_eq_deriv_LSeries h1,χ.LFunction_eq_LSeries h1,← neg_div]
      exact χ.LSeries_twist_vonMangoldt_eq h1
    rw [hL]
    rfl
  have hy₀ : 0 < y := zero_lt_one.trans hy
  have hc : ContinuousAt g (Real.log y) :=
    ((complexPrimeRamp_continuous a).comp Real.continuous_exp).continuousAt
  have h := vertical_laplace_inversion g F 3 (complexPrimeRamp_weighted_integrable a hA)
    hLap (by simp only [point_eq] at hI; exact hI) (Real.log y) (Real.log_pos hy) hc
  have hP (t : ℝ) : Complex.exp (point 3 t*(Real.log y:ℂ)) = (y:ℂ)^(point 3 t) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy₀.ne'),← Complex.ofReal_log hy₀.le,mul_comm]
  simp_rw [← point_eq] at h
  change (1/(2*(Real.pi:ℂ)))*(∫ t : ℝ,
    Complex.exp (point 3 t*(Real.log y:ℂ))*F (point 3 t)) =
      complexPrimeRamp a (Real.exp (Real.log y)) at h
  rw [Real.exp_log hy₀] at h
  simp_rw [hP] at h
  simpa only [rampIntegrand_eq] using h

end MasulloDirichletEndpoint

open Complex Set Finset Filter Topology Metric MeasureTheory Asymptotics ArithmeticFunction
open scoped Interval Classical

noncomputable section

namespace MasulloDirichletEndpoint

private theorem halfwidth_norm_le (z : ℂ) (c : ℝ) (_hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hz : c ≤ |z.re|) : (c/2)*(1+|z.im|) ≤ ‖z‖ := by
  have h1 : c ≤ ‖z‖ := hz.trans (abs_re_le_norm _)
  have h2 : c*|z.im| ≤ ‖z‖ :=
    (mul_le_of_le_one_left (abs_nonneg _) hc₁).trans (abs_im_le_norm _)
  linarith

private theorem denominator_lower_of_real_parts (z : ℂ) {c d : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hcZ : c ≤ |z.re|) (hdZ : d ≤ |z.re-1|) :
    (c*d/4)*(1+|z.im|)^2 ≤ ‖z‖*‖z-1‖ := by
  have h1 := halfwidth_norm_le z c hc hc₁ hcZ
  have h2 := halfwidth_norm_le (z-1) d hd hd₁ (by simpa only [sub_re,one_re] using hdZ)
  simp only [sub_im,one_im,sub_zero] at h2
  calc
    _ = ((c/2)*(1+|z.im|))*((d/2)*(1+|z.im|)) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

private theorem denominator_lower_high (z : ℂ) (h : 1 ≤ |z.im|) :
    (1/4:ℝ)*(1+|z.im|)^2 ≤ ‖z‖*‖z-1‖ := by
  have h1 : (1+|z.im|)/2 ≤ ‖z‖ := (by linarith : (1+|z.im|)/2 ≤ |z.im|).trans (abs_im_le_norm _)
  have h2 : (1+|z.im|)/2 ≤ ‖z-1‖ := by
    have h' := abs_im_le_norm (z-1)
    simp only [sub_im,one_im,sub_zero] at h'
    exact (by linarith : (1+|z.im|)/2 ≤ |z.im|).trans h'
  calc
    _ = ((1+|z.im|)/2)*((1+|z.im|)/2) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

private theorem norm_unweightedRampTransform_le {f : ℂ → ℂ} {z : ℂ} {d : ℝ} (hd : 0 < d)
    (hDen : d*(1+|z.im|)^2 ≤ ‖z‖*‖z-1‖) :
    ‖unweightedRampTransform f z‖ ≤ d⁻¹*weightedLogDeriv f z := by
  have hW : 0 < 1+|z.im| := by positivity
  unfold unweightedRampTransform weightedLogDeriv quadraticWeight
  rw [norm_div,norm_neg,norm_mul]
  calc
    _ ≤ ‖logDeriv f z‖/(d*(1+|z.im|)^2) := by
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hDen
    _ = _ := by
      rw [show (1+|z.im|)^(-2:ℝ) = ((1+|z.im|)^2)⁻¹ by
        rw [Real.rpow_neg hW.le,Real.rpow_two],div_eq_mul_inv,mul_inv]
      ring

private theorem norm_rampIntegrand_le {f : ℂ → ℂ} {z : ℂ} {d y β : ℝ} (hy : 1 ≤ y) (hd : 0 < d)
    (hz : z.re ≤ β) (hDen : d*(1+|z.im|)^2 ≤ ‖z‖*‖z-1‖) :
    ‖rampIntegrand f y z‖ ≤ (d⁻¹*y^β)*weightedLogDeriv f z := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hW : 0 ≤ weightedLogDeriv f z :=
    mul_nonneg (quadraticWeight_nonneg _) (norm_nonneg _)
  rw [rampIntegrand_eq,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy₀]
  calc
    _ ≤ y^β*(d⁻¹*weightedLogDeriv f z) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy hz)
        (norm_unweightedRampTransform_le hd hDen) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem integrable_quadraticWeight : Integrable quadraticWeight := by
  have h := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
    (r := 2) (by norm_num)
  change Integrable (fun t : ℝ => quadraticWeight t)
  simpa only [quadraticWeight,Real.norm_eq_abs] using h

private theorem integrable_right_unweighted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) :
    Integrable (fun t : ℝ => unweightedRampTransform χ.LFunction (point 3 t)) := by
  let f := χ.LFunction
  have hD : Differentiable ℂ f := fun z => χ.differentiableAt_LFunction z (.inr hχ)
  obtain ⟨M,hM,hBounds⟩ := norm_logDeriv_right χ
  have hP : Continuous (point 3) := by
    change Continuous (fun t : ℝ => point 3 t)
    simp_rw [point_eq]
    fun_prop
  have h₀ (t : ℝ) : point 3 t ≠ 0 := Complex.ne_zero_of_re_pos (by norm_num)
  have h₁ (t : ℝ) : point 3 t-1 ≠ 0 := Complex.ne_zero_of_re_pos (by norm_num [Complex.sub_re])
  have hL : Continuous (fun t : ℝ => logDeriv f (point 3 t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (analytic_logDeriv_at hD (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simp))).continuousAt.comp hP.continuousAt
  have hF : Continuous (fun t : ℝ => unweightedRampTransform f (point 3 t)) :=
    hL.neg.div (hP.mul (hP.sub continuous_const)) (fun t => mul_ne_zero (h₀ t) (h₁ t))
  apply (integrable_quadraticWeight.const_mul (4*M)).mono' hF.aestronglyMeasurable
  refine Eventually.of_forall (fun t => ?_)
  have hDen := denominator_lower_of_real_parts (point 3 t)
    (c := 1) (d := 1) zero_le_one le_rfl zero_le_one le_rfl (by simp) (by simp; norm_num)
  norm_num only [one_mul] at hDen
  refine (norm_unweightedRampTransform_le (by norm_num : 0 < (1/4:ℝ)) hDen).trans ?_
  have h := hBounds (point 3 t) (by norm_num)
  simp only [weightedLogDeriv,point_im]
  norm_num
  nlinarith only [mul_nonneg (quadraticWeight_nonneg t) (sub_nonneg.mpr h)]

private theorem height_tendsto {T : ℕ → ℝ} (hT : ∀ n : ℕ, (n:ℝ)+1 < T n) :
    Tendsto T atTop atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n] with m hm
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  linarith [hT m]

private theorem contour_limit {f : ℂ → ℂ} {a : ℝ} {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop)
    (hL : Integrable (fun t : ℝ => f (point a t))) (hR : Integrable (fun t : ℝ => f (point 3 t)))
    (hBot : Tendsto (fun n => HIntegral f a 3 (-T n)) atTop (𝓝 0))
    (hTop : Tendsto (fun n => HIntegral f a 3 (T n)) atTop (𝓝 0)) :
    Tendsto (fun n => RectangleIntegral' f (point a (-T n)) (point 3 (T n))) atTop
      (𝓝 ((1/(2*(Real.pi:ℂ)))*((∫ t : ℝ, f (point 3 t))-(∫ t : ℝ, f (point a t))))) := by
  let L := ∫ t : ℝ, f (point a t)
  let R := ∫ t : ℝ, f (point 3 t)
  have hNeg := tendsto_neg_atTop_atBot.comp hT
  have hLV : Tendsto (fun n => VIntegral f a (-T n) (T n)) atTop (𝓝 (I*L)) := by
    have hx := (intervalIntegral_tendsto_integral hL hNeg hT).const_mul I
    simpa only [VIntegral,smul_eq_mul,point_eq,Function.comp_apply,L] using hx
  have hRV : Tendsto (fun n => VIntegral f 3 (-T n) (T n)) atTop (𝓝 (I*R)) := by
    have hx := (intervalIntegral_tendsto_integral hR hNeg hT).const_mul I
    simpa only [VIntegral,smul_eq_mul,point_eq,Function.comp_apply,R] using hx
  have hLim := (((hBot.sub hTop).add hRV).sub hLV).const_mul (1/(2*(Real.pi:ℂ)*I))
  have hI : (1/(2*(Real.pi:ℂ)*I))*(I*R-I*L) = (1/(2*(Real.pi:ℂ)))*(R-L) := by
    field_simp [I_ne_zero]
  simpa only [RectangleIntegral',RectangleIntegral,point_re,point_im,smul_eq_mul,
    zero_sub_zero,zero_add,hI,L,R] using hLim


private theorem measurable_rampIntegrand {f : ℂ → ℂ} (hf : Measurable f) {y : ℝ} (hy : 0 < y) :
    Measurable (rampIntegrand f y) := by
  let : NeZero (y:ℂ) := ⟨by exact_mod_cast hy.ne'⟩
  have hP : Measurable (fun z : ℂ => (y:ℂ)^z) :=
    (differentiable_const_cpow_of_neZero _).continuous.measurable
  have hW : Measurable (rampWeight y) :=
    hP.neg.div (measurable_id.mul (measurable_id.sub_const 1))
  exact hW.mul ((measurable_deriv f).div hf)


private theorem zero_free_rectangle {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {y a T : ℝ} (hy : 0 < y) (ha : 0 < a) (ha1 : a < 1) (hT : 0 < T)
    (hn : ∀ z : ℂ, a ≤ z.re → χ.LFunction z ≠ 0) :
    RectangleIntegral' (rampIntegrand χ.LFunction y) (point a (-T)) (point 3 T) =
      -(y:ℂ)*logDeriv χ.LFunction 1 := by
  let f := χ.LFunction
  have hf : Differentiable ℂ f := fun z => χ.differentiableAt_LFunction z (.inr hχ)
  have hb : a ≤ (3:ℝ) := by linarith
  have ht : -T ≤ T := by linarith
  have h1 : f 1 ≠ 0 := hn 1 (by simpa using ha1.le)
  have hh : RectangleIntegral' (rampIntegrand f y) (point a (-T)) (point 3 T) =
      ∑ z ∈ ({1} : Finset ℂ), rampResidue f y z := by
    apply Zeta23.Analytic.residueTheorem_finset hb ht ({1} : Finset ℂ) (rampResidue f y)
    · intro z hz
      simp only [Finset.mem_singleton] at hz
      subst z
      exact rectangle_mem_nhds (by simpa using ha1) (by simp)
        (by simpa using neg_lt_zero.mpr hT) (by simpa using hT)
    · intro z hz
      have hx := (Complex.mem_reProdIm.mp hz.1).1
      simp only [point_re,uIcc_of_le hb,Set.mem_Icc] at hx
      have hz1 : z ≠ 1 := by simpa using hz.2
      exact ((analytic_rampWeight hy (Complex.ne_zero_of_re_pos (ha.trans_le hx.1)) hz1).mul
        (analytic_logDeriv_at hf (hn z hx.1))).differentiableAt.differentiableWithinAt
    · intro z hz
      simp only [Finset.mem_singleton] at hz
      subst z
      exact residue_at_one hf h1 hy
  simpa [rampResidue] using hh

theorem _root_.P2MRelease.sol_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (α σ : ℝ) (hα : 0 < α) (hασ : α < σ) (hσ : σ < 1)
    (hZero : ∀ z : ℂ, α < z.re → χ.LFunction z ≠ 0) :
    let s (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let F (t : ℝ) : ℂ := -logDeriv χ.LFunction (s t) / (s t * (s t - 1))
    Integrable F ∧ ∀ y : ℝ, 1 < y →
      (∑ n ∈ range (⌊y⌋₊ + 1), (vonMangoldt n : ℂ) * χ (n : ZMod q) *
        (max (y / (n : ℝ) - 1) 0 : ℝ)) +
        (y : ℂ) * (deriv χ.LFunction 1 / χ.LFunction 1) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, (y : ℂ) ^ s t * F t := by
  let f := χ.LFunction
  have hd : Differentiable ℂ f := fun z => χ.differentiableAt_LFunction z (.inr hχ)
  have hσ0 := hα.trans hασ
  have hσ3 : σ ≤ 3 := by linarith
  have hn : ∀ z : ℂ, σ ≤ z.re → f z ≠ 0 := fun z hz => hZero z (hασ.trans_le hz)
  obtain ⟨C,hC,hbound⟩ := native_mellin_strip_growth χ hχ α σ hα hασ hσ hZero
  have hw {z : ℂ} (hl : σ ≤ z.re) (hr : z.re ≤ 3) :
      weightedLogDeriv f z ≤ C*(1+|z.im|)^(-(3/2):ℝ) := by
    have h := hbound z hl hr
    have hx : 0 < 1+|z.im| := by positivity
    calc
      weightedLogDeriv f z ≤ (1+|z.im|)^(-2:ℝ)*(C*(1+|z.im|)^((1:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left h (quadraticWeight_nonneg _)
      _ = C*(1+|z.im|)^(-(3/2):ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hx]; norm_num
  have hCv (r : ℝ) : Continuous (point r) := by
    change Continuous (fun t : ℝ => point r t)
    simp_rw [point_eq]; fun_prop
  let d := σ*(1-σ)/4
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hDen (t : ℝ) : d*(1+|t|)^2 ≤ ‖point σ t‖*‖point σ t-1‖ := by
    apply denominator_lower_of_real_parts (point σ t) (c := σ) (d := 1-σ) hσ0.le hσ.le (by linarith) (by linarith)
    · exact le_abs_self _
    · simp only [point_re,abs_of_nonpos (sub_nonpos.mpr hσ.le)]
      linarith
  have hInt : Integrable (fun t : ℝ => unweightedRampTransform f (point σ t)) := by
    have hm : Measurable (fun z => unweightedRampTransform f z) :=
      (((measurable_deriv f).div hd.continuous.measurable).neg).div
        (measurable_id.mul (measurable_id.sub_const 1))
    have hpow := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
      (r := 3/2) (by norm_num)
    have hmajor : Integrable (fun t : ℝ => (d⁻¹*C)*(1+|t|)^(-(3/2):ℝ)) := by
      simpa only [Real.norm_eq_abs] using hpow.const_mul (d⁻¹*C)
    apply hmajor.mono' (hm.comp (hCv _).measurable).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    calc
      _ ≤ d⁻¹ * weightedLogDeriv f (point σ t) := norm_unweightedRampTransform_le hd0 (hDen t)
      _ ≤ d⁻¹*(C*(1+|t|)^(-(3/2):ℝ)) := mul_le_mul_of_nonneg_left (hw le_rfl hσ3) (by positivity)
      _ = _ := by ring
  dsimp only
  constructor
  · simpa only [point_eq,unweightedRampTransform,f] using hInt
  intro y hy
  let F := rampIntegrand f y
  let c : ℂ := 1/(2*(Real.pi:ℂ))
  have hy0 : 0 < y := by linarith
  have hR := integrable_right_unweighted χ hχ
  have hi (a : ℝ) (ha : Integrable (fun t : ℝ => unweightedRampTransform f (point a t))) :
      Integrable (fun t : ℝ => F (point a t)) := by
    have hm := measurable_rampIntegrand hd.continuous.measurable hy0
    apply (ha.norm.const_mul (y^a)).mono' (hm.comp (hCv _).measurable).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖rampIntegrand f y (point a t)‖ ≤ _
    rw [rampIntegrand_eq,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy0,point_re]
  let T (n : ℕ) : ℝ := (n:ℝ)+2
  have hT : Tendsto T atTop atTop := height_tendsto (by intro n; dsimp [T]; linarith)
  have hpos (n : ℕ) : 1 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hH (t : ℝ) (ht : 1 ≤ |t|) :
      ‖HIntegral F σ 3 t‖ ≤ ((4*y^(3:ℝ))*C*|3-σ|)*(1+|t|)^(-(3/2):ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := σ) (b := 3) (f := fun x : ℝ => F (point x t))
      (C := ((4*y^(3:ℝ))*C)*(1+|t|)^(-(3/2):ℝ)) (by
        intro x hx
        rw [Set.uIoc_of_le hσ3] at hx
        have hq := norm_rampIntegrand_le (f := f) (z := point x t) hy.le
          (d := 1/4) (by norm_num) (β := 3) hx.2
          (denominator_lower_high _ ht)
        norm_num at hq
        calc
          _ ≤ (4*y^(3:ℝ))*weightedLogDeriv f (point x t) := by simpa [F,Real.rpow_natCast] using hq
          _ ≤ (4*y^(3:ℝ))*(C*(1+|t|)^(-(3/2):ℝ)) := mul_le_mul_of_nonneg_left (hw hx.1.le hx.2) (by positivity)
          _ = _ := by ring)
    rw [HIntegral]
    simp_rw [← point_eq]
    exact h.trans_eq (by ring)
  have hpow : Tendsto (fun n : ℕ => (1+T n)^(-(3/2):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp (height_tendsto (T := fun n => 1+T n) (by intro n; dsimp [T]; linarith))
  have hlim (sg : ℕ → ℝ) (ha : ∀ n, |sg n| = T n) :
      Tendsto (fun n => HIntegral F σ 3 (sg n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
      simpa only [mul_zero] using hpow.const_mul ((4*y^(3:ℝ))*C*|3-σ|))
    refine Eventually.of_forall fun n => ?_
    have h := hH (sg n) (by rw [ha]; exact hpos n)
    simpa only [ha] using h
  have h := contour_limit hT (hi σ hInt) (hi 3 hR)
    (hlim _ (fun n => by rw [abs_neg,abs_of_nonneg (by linarith [hpos n])]))
    (hlim _ (fun n => abs_of_nonneg (by linarith [hpos n])))
  have heq : (fun n => RectangleIntegral' F (point σ (-T n)) (point 3 (T n))) =
      (fun _ : ℕ => -(y:ℂ)*logDeriv f 1) := by
    funext n
    exact zero_free_rectangle χ hχ hy0 hσ0 hσ (by linarith [hpos n]) hn
  rw [heq] at h
  have hr := tendsto_nhds_unique h tendsto_const_nhds
  have hright := right_inverse_ramp χ hy hR
  change c*((∫ t : ℝ, F (point 3 t)) - (∫ t : ℝ, F (point σ t))) = -(y:ℂ)*logDeriv f 1 at hr
  change c*(∫ t : ℝ, F (point 3 t)) = _ at hright
  rw [mul_sub,hright] at hr
  simp only [← point_eq]
  change complexPrimeRamp (fun n => χ (n:ZMod q)) y + (y:ℂ)*logDeriv f 1 = c*(∫ t : ℝ, (y:ℂ)^(point σ t)*unweightedRampTransform f (point σ t))
  simp_rw [← rampIntegrand_eq]
  change complexPrimeRamp (fun n => χ (n:ZMod q)) y + (y:ℂ)*logDeriv f 1 = c*(∫ t : ℝ, F (point σ t))
  linear_combination hr

end MasulloDirichletEndpoint
