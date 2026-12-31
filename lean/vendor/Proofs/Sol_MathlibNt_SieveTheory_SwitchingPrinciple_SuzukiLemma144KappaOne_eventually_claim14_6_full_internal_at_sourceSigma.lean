/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.eventually_claim14_6_full_internal_at_sourceSigma`, Prove2Me theorem d4fda957-c174-5dc5-a5ba-de10ec13be62
  https://prove2.me/theorems/d4fda957-c174-5dc5-a5ba-de10ec13be62
Submission cfcfa398-38fd-47f2-bd6a-e1314ec9e90c by bm,
  submitted 2026-12-23 07:48 UTC, accepted 2026-12-23 07:49 UTC.
Statement by bm, published 2026-12-23 07:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_eventually_claim14_6_full_internal_at_sourceSigma`;
  36 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim146Quantitative
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCutoffClaim146iiiSanitized
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDDEUnitShiftRatioSanitized
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1028FirstCrossing
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiMovingClaim146iIICorrected
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiMovingDerivat_aeacec10e25e
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection10Cuto_ca5dedbebfa5
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13BridgeAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13MajorantsFinal
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PQBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Qhat_4fb9759bf888
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSourceClaim146AssemblyNext
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Theorems.Thm_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_moving_claim14_6_iii_of_section13HatSourceContract

section
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
namespace ErrorSign
end ErrorSign
/-- Algebraic identity (14.14), specialized to κ=1. -/
private theorem equation14_14
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    qD H sign D d Δ t * t =
      (1 + t ^ d / Real.log D) ^ (t - 1) *
        (t - 1) ^ (H.kappaHat + 1) * H.T sign (t - 1) *
          (t / (t - 1)) ^ (1 + Δ) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hratio : 0 < t / (t - 1) := div_pos ht0 htm0
  rw [qD]
  rw [show H.kappaHat - 1 + 1 = H.kappaHat by ring]
  rw [Real.rpow_add htm0, Real.rpow_add hratio]
  rw [Real.rpow_one, Real.rpow_one]
  field_simp
/-- Algebraic identity (14.15), specialized to κ=1. -/
private theorem equation14_15
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    lambda H sign D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) =
      qD H sign D d Δ t * t := by
  rw [lambda]
  norm_num
  exact (equation14_14 H sign D d Δ t ht).symm
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
@[simp] private theorem lambda_eq_perturb_mul_weightedHat
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) :
    lambda H sign D d ε t =
      (1 + (t + ε) ^ d / Real.log D) ^ t * weightedHat H sign t := by
  norm_num [lambda, weightedHat, Section13HatLayers.kappaHat]
  ac_rfl
/-- Multiplying two nonnegative antitone functions preserves antitonicity on a
fixed set.  This is the algebraic engine in the high-range part of Claim
14.6(ii), after (14.15). -/
private theorem AntitoneOn.mul_nonneg_on {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : AntitoneOn f S) (hg : AntitoneOn g S)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    AntitoneOn (fun x => f x * g x) S := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)
/-- The elementary ratio factor in (14.15) is antitone on `(1,∞)` whenever
`1+Δ ≥ 0`. -/
private theorem ratio_rpow_antitoneOn_Ioi {Δ : ℝ} (hΔ : -1 ≤ Δ) :
    AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) (Ioi 1) := by
  intro x hx y hy hxy
  have hxm : 0 < x - 1 := sub_pos.mpr hx
  have hym : 0 < y - 1 := sub_pos.mpr hy
  have hratio : y / (y - 1) ≤ x / (x - 1) := by
    rw [div_le_div_iff₀ hym hxm]
    nlinarith
  exact Real.rpow_le_rpow
    (div_nonneg (zero_lt_one.trans hy).le (sub_nonneg.mpr hy.le)) hratio (by linarith)
/-- A source-neutral high-range form of Claim 14.6(ii).  It makes explicit that
(14.15) reduces the claim to antitonicity of the shifted `Λ₁` factor and of the
ratio power.  Suzuki treats the short remaining interval separately using
(T4); it is not a consequence of Claim 14.6(i) alone. -/
private theorem qD_mul_antitoneOn_of_factors
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hRatio : AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1))
    (hRatio0 : ∀ t ∈ S, 0 ≤ (t / (t - 1)) ^ (1 + Δ))
    (hgt1 : ∀ t ∈ S, 1 < t) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  intro x hx y hy hxy
  change qD H sign.opposite D d Δ y * y ≤ qD H sign.opposite D d Δ x * x
  rw [← equation14_15 H sign.opposite D d Δ x (hgt1 x hx),
      ← equation14_15 H sign.opposite D d Δ y (hgt1 y hy)]
  exact AntitoneOn.mul_nonneg_on hLambda hRatio hLambda0 hRatio0 hx hy hxy
/-- High-range Claim 14.6(ii) with the ratio monotonicity discharged.  The only
remaining analytic input is decrease of the shifted `Λ₁` factor. -/
private theorem qD_mul_antitoneOn_of_shifted_lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hΔ : -1 ≤ Δ) (hS : S ⊆ Ioi (1 : ℝ))
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1)) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  apply qD_mul_antitoneOn_of_factors H sign D d Δ hLambda
  · exact (ratio_rpow_antitoneOn_Ioi hΔ).mono hS
  · exact hLambda0
  · intro t ht
    exact Real.rpow_nonneg
      (div_nonneg (zero_lt_one.trans (hS ht)).le (sub_nonneg.mpr (hS ht).le)) _
  · exact fun t ht => hS ht
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma perturbationSlope_le
    {D d ε t σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (htσ : t ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    perturbationSlope D d ε t ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := t + ε
  let u := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
  have hu0 : 0 ≤ u := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + u := by linarith
  have hBpos : 0 < 1 + u := lt_of_lt_of_le (by norm_num) hB1
  have hlogB : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hBpos]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + u) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hσ0 : 0 ≤ σ := ht0.trans htσ
  have hterm1 : (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) =
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) by ring]
    calc
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) ≤
          t * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv ht0
      _ ≤ t * (d * x ^ d / Real.log D) := by
        gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by
        gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d :=
    Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, u] at *
  calc
    Real.log (1 + (t + ε) ^ d / Real.log D) +
        t * (d * (t + ε) ^ (d - 1) / Real.log D) /
          (1 + (t + ε) ^ d / Real.log D) ≤
        (t + ε) ^ d / Real.log D +
          σ * (d * (t + ε) ^ d / Real.log D) := add_le_add hlogB hterm1
    _ = (1 + σ * d) * (t + ε) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
      gcongr
private lemma rpow_deriv_factor {B F t : ℝ} (hB : 0 < B) :
    F * t * B ^ (t - 1) + B ^ t * Real.log B =
      B ^ t * (Real.log B + t * F / B) := by
  rw [Real.rpow_sub hB, Real.rpow_one]
  field_simp [ne_of_gt hB]
  ring
private lemma hasDerivAt_perturbation
    {D d ε t : ℝ} (hlog : 0 < Real.log D) (hte : 0 < t + ε) :
    HasDerivAt (perturbation D d ε)
      (perturbation D d ε t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D))) t := by
  let B : ℝ → ℝ := fun x => 1 + (x + ε) ^ d / Real.log D
  have hpow0 := ((hasDerivAt_id t).add_const ε).rpow_const
    (p := d) (Or.inl (ne_of_gt hte))
  have hpow : HasDerivAt (fun x : ℝ => (x + ε) ^ d)
      (d * (t + ε) ^ (d - 1)) t := by
    convert hpow0 using 1 <;> simp only [id_eq]; ring
  have hB : HasDerivAt B (d * (t + ε) ^ (d - 1) / Real.log D) t := by
    simpa [B] using hpow.div_const (Real.log D) |>.const_add 1
  have hBpos : 0 < B t := by
    dsimp [B]
    have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
    linarith
  have hout := hB.rpow (hasDerivAt_id t) hBpos
  have hout' : HasDerivAt (fun x => B x ^ x)
      ((d * (t + ε) ^ (d - 1) / Real.log D) * t * B t ^ (t - 1) +
        B t ^ t * Real.log (B t)) t := by
    simpa only [id_eq, one_mul] using hout
  have hfac := rpow_deriv_factor (B := B t)
    (F := d * (t + ε) ^ (d - 1) / Real.log D) (t := t) hBpos
  rw [show perturbation D d ε = fun x => B x ^ x by rfl]
  change HasDerivAt (fun x => B x ^ x)
    (B t ^ t * (Real.log (B t) +
      t * (d * (t + ε) ^ (d - 1) / Real.log D) / B t)) t
  rw [← hfac]
  exact hout'
private lemma hasDerivAt_lambda_of_contract
    {H : Section13HatLayers} {β D d ε t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (hte : 0 < t + ε)
    (hthreshold : β + sign.epsilon < t) :
    HasDerivAt (lambda H sign D d ε)
      (perturbation D d ε t *
        (weightedHat H sign t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) -
          t * H.T sign.opposite (t - 1))) t := by
  have hfun : lambda H sign D d ε =
      fun x => perturbation D d ε x * weightedHat H sign x := by
    funext x
    simp only [lambda_eq_perturb_mul_weightedHat, perturbation]
  rw [hfun]
  change HasDerivAt (perturbation D d ε * weightedHat H sign)
    (perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1))) t
  have hp := hasDerivAt_perturbation (d := d) hlog hte
  have hw := hH.dde sign t hthreshold
  have hprod := hp.mul hw
  rw [show perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1)) =
      perturbation D d ε t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) * weightedHat H sign t +
        perturbation D d ε t * (-t * H.T sign.opposite (t - 1)) by ring]
  exact hprod
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma hasDerivAt_shifted_perturbation
    {D d t : ℝ} (hlog : 0 < Real.log D) (ht : 1 < t) :
    HasDerivAt (fun x => perturbation D d 1 (x - 1))
      (perturbation D d 1 (t - 1) * perturbationSlope D d 1 (t - 1)) t := by
  simpa only [Function.comp_def, id_eq, one_mul, mul_one, perturbationSlope, sub_add_cancel] using
    ((hasDerivAt_perturbation (D := D) (d := d) (ε := 1)
      (t := t - 1) hlog (by linarith)).comp t ((hasDerivAt_id t).sub_const 1))
private lemma hasDerivAt_ratio_rpow
    {Δ t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => (x / (x - 1)) ^ (1 + Δ))
      (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hr : 0 < t / (t - 1) := div_pos ht0 htm0
  have hq : HasDerivAt (fun x : ℝ => x / (x - 1)) (-1 / (t - 1) ^ 2) t := by
    have h' : HasDerivAt (fun x : ℝ => x / (x - 1))
        ((1 * (t - 1) - t * 1) / (t - 1) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) (ne_of_gt htm0)
    apply h'.congr_deriv
    ring
  have hp := hq.rpow_const (p := 1 + Δ) (Or.inl (ne_of_gt hr))
  convert hp using 1
  rw [Real.rpow_sub_one (ne_of_gt hr)]
  field_simp [ne_of_gt ht0, ne_of_gt htm0, ne_of_gt hr]
/-- The slope estimate needed on Suzuki's T4 interval.  Unlike the high-range
version, the shifted argument `u = t - 1` need only be nonnegative; the base
`u + 1` is still at least one. -/
private lemma perturbationSlope_shift_one_le
    {D d u σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (huσ : u ≤ σ) :
    perturbationSlope D d 1 u ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := u + 1
  let z := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + z := by linarith
  have hlogB : Real.log (1 + z) ≤ z := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hB1)]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have hσ0 : 0 ≤ σ := hu.trans huσ
  have hterm : u * (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show u * (d * x ^ (d - 1) / Real.log D) / (1 + z) =
      u * ((d * x ^ (d - 1) / Real.log D) / (1 + z)) by ring]
    calc
      _ ≤ u * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv hu
      _ ≤ u * (d * x ^ d / Real.log D) := by gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d := Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, z] at *
  calc
    Real.log (1 + (u + 1) ^ d / Real.log D) +
        u * (d * (u + 1) ^ (d - 1) / Real.log D) /
          (1 + (u + 1) ^ d / Real.log D) ≤
        (u + 1) ^ d / Real.log D +
          σ * (d * (u + 1) ^ d / Real.log D) := add_le_add hlogB hterm
    _ = (1 + σ * d) * (u + 1) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by gcongr
private lemma qD_mul_eq_short_minus
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (hH : Section13HatContract H β) (ht : 1 < t) (htop : t ≤ β + 2) :
    qD H ErrorSign.plus D d Δ t * t =
      (β - 1) * perturbation D d 1 (t - 1) *
        (t / (t - 1)) ^ (1 + Δ) := by
  rw [← equation14_15 H ErrorSign.plus D d Δ t ht]
  rw [lambda_eq_perturb_mul_weightedHat]
  rw [hH.initial_plus (t - 1) (by linarith) (by linarith)]
  simp only [perturbation]
  ring
private lemma qD_mul_antitoneOn_short_minus
    {H : Section13HatLayers} {β D d Δ τ σ ρ : ℝ}
    (hH : Section13HatContract H β)
    (hd : 0 ≤ d) (_hΔ : -1 ≤ Δ) (hρ : 0 < ρ)
    (hlog : 0 < Real.log D)
    (hDlarge : (1 + σ * d) * (σ + 1) ^ d ≤ ρ * Real.log D)
    (hτlower : β ≤ τ) (hτupper : τ ≤ β + 2) (hτσ : τ ≤ σ)
    (hshort : ρ * (σ * (σ - 1)) ≤ 1 + Δ) :
    AntitoneOn (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc β τ) := by
  have hβ1 : 1 < β := hH.beta_gt_one
  let f : ℝ → ℝ := fun t =>
    (β - 1) * perturbation D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ)
  have hEq : ∀ t ∈ Ioc β τ, qD H ErrorSign.plus D d Δ t * t = f t := by
    intro t ht
    exact qD_mul_eq_short_minus hH (hβ1.trans ht.1) (ht.2.trans hτupper)
  have hf : AntitoneOn f (Icc β τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc β τ)
    · intro t ht
      have ht1 : 1 < t := hβ1.trans_le ht.1
      exact ((((hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (hasDerivAt_ratio_rpow ht1)).continuousAt.continuousWithinAt)
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have ht1 : 1 < t := hβ1.trans_le htI.1
      exact (((hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (hasDerivAt_ratio_rpow ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have htβ : β < t := by
        rw [interior_Icc] at ht
        exact ht.1
      have ht1 : 1 < t := hβ1.trans htβ
      have htσ : t ≤ σ := htI.2.trans hτσ
      have hslope := perturbationSlope_shift_one_le (D := D) (d := d)
        (u := t - 1) (σ := σ) hlog hd (by linarith) (by linarith)
      have hC : (1 + σ * d) * (σ + 1) ^ d / Real.log D ≤ ρ :=
        (div_le_iff₀ hlog).2 (by simpa [mul_comm] using hDlarge)
      have hslopeρ : perturbationSlope D d 1 (t - 1) ≤ ρ := hslope.trans hC
      have htt : 0 < t * (t - 1) := mul_pos (zero_lt_one.trans ht1) (sub_pos.mpr ht1)
      have httσ : t * (t - 1) ≤ σ * (σ - 1) := by nlinarith
      have hratio : ρ ≤ (1 + Δ) / (t * (t - 1)) := by
        rw [le_div_iff₀ htt]
        calc
          ρ * (t * (t - 1)) ≤ ρ * (σ * (σ - 1)) :=
            mul_le_mul_of_nonneg_left httσ hρ.le
          _ ≤ 1 + Δ := hshort
      have hbracket : perturbationSlope D d 1 (t - 1) -
          (1 + Δ) / (t * (t - 1)) ≤ 0 := by linarith
      have hp0 : 0 ≤ perturbation D d 1 (t - 1) := by
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht1).le _) hlog.le
        simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
      have hr0 : 0 ≤ (t / (t - 1)) ^ (1 + Δ) := Real.rpow_nonneg
        (div_nonneg (zero_lt_one.trans ht1).le (sub_pos.mpr ht1).le) _
      have hβ0 : 0 ≤ β - 1 := by linarith
      have hderiv : deriv f t =
          ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) := by
        have hraw := (((hasDerivAt_shifted_perturbation
          (D := D) (d := d) (t := t) hlog ht1).const_mul (β - 1)).mul
          (hasDerivAt_ratio_rpow (Δ := Δ) (t := t) ht1)).deriv
        change deriv ((fun y => (β - 1) * perturbation D d 1 (y - 1)) *
          fun x => (x / (x - 1)) ^ (1 + Δ)) t = _
        rw [hraw]
        ring
      rw [hderiv]
      rw [show ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) =
          (β - 1) * perturbation D d 1 (t - 1) *
            (t / (t - 1)) ^ (1 + Δ) *
              (perturbationSlope D d 1 (t - 1) - (1 + Δ) / (t * (t - 1))) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hβ0 hp0) hr0) hbracket
  intro x hx y hy hxy
  change qD H ErrorSign.plus D d Δ y * y ≤ qD H ErrorSign.plus D d Δ x * x
  rw [hEq x hx, hEq y hy]
  exact hf ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
open scoped Classical
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
private lemma compactDerivativeRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (M : ℝ) :
    ContinuousOn (compactDerivativeRatio H sign) (Icc 2 M) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have htm0 : 0 < t - 1 := by linarith [ht.1]
  have hTt : ContinuousAt (H.T sign) t :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds ht0)
  have hTop : ContinuousAt (H.T sign.opposite) (t - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds htm0)
  have hshift : ContinuousAt (fun x : ℝ => H.T sign.opposite (x - 1)) t :=
    hTop.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hnum : ContinuousAt (fun x : ℝ => x * H.T sign.opposite (x - 1)) t :=
    continuousAt_id.mul hshift
  have hden : ContinuousAt (weightedHat H sign) t := by
    change ContinuousAt (fun x : ℝ => x ^ 2 * H.T sign x) t
    exact (continuousAt_id.pow 2).mul hTt
  have hden_ne : weightedHat H sign t ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt ht0))
      (ne_of_gt (hH.positive sign t ht0))
  exact (hnum.div hden hden_ne).continuousWithinAt
private lemma compactDerivativeRatio_pos
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {t : ℝ} (ht : 2 ≤ t) :
    0 < compactDerivativeRatio H sign t := by
  have ht0 : 0 < t := by linarith
  have htm0 : 0 < t - 1 := by linarith
  apply div_pos
  · exact mul_pos ht0 (hH.positive sign.opposite (t - 1) htm0)
  · dsimp [weightedHat]
    exact mul_pos (sq_pos_of_pos ht0) (hH.positive sign t ht0)
/-- On a fixed compact head, the two DDE/weighted-hat ratios admit common
strictly positive lower and finite upper bounds.  Both bounds are independent
of the sign, of `ε ∈ {0,1}`, and of the point in the head. -/
private theorem exists_compactDerivativeRatio_bounds
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {M : ℝ} (hM : 3 ≤ M) :
    ∃ m B : ℝ, 0 < m ∧
      ∀ (sign : ErrorSign) (t : ℝ), t ∈ Icc 2 M →
        m ≤ compactDerivativeRatio H sign t ∧
          compactDerivativeRatio H sign t ≤ B := by
  have hne : (Icc (2 : ℝ) M).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨tp, htp, hpmin⟩ := isCompact_Icc.exists_isMinOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.plus M)
  obtain ⟨tm, htm, hmmin⟩ := isCompact_Icc.exists_isMinOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.minus M)
  obtain ⟨up, hup, hpmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.plus M)
  obtain ⟨um, hum, hmmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.minus M)
  let m := min (compactDerivativeRatio H ErrorSign.plus tp)
    (compactDerivativeRatio H ErrorSign.minus tm)
  let B := max (compactDerivativeRatio H ErrorSign.plus up)
    (compactDerivativeRatio H ErrorSign.minus um)
  have hmpos : 0 < m := lt_min
    (compactDerivativeRatio_pos hH ErrorSign.plus htp.1)
    (compactDerivativeRatio_pos hH ErrorSign.minus htm.1)
  refine ⟨m, B, hmpos, ?_⟩
  intro sign t ht
  cases sign with
  | plus =>
      exact ⟨(min_le_left _ _).trans (hpmin ht),
        (hpmax ht).trans (le_max_left _ _)⟩
  | minus =>
      exact ⟨(min_le_right _ _).trans (hmmin ht),
        (hmmax ht).trans (le_max_right _ _)⟩
/-- Claim 14.6(i), compact-head part: after one threshold depending only on the
fixed endpoint `M` (and on `H,d`), the exact derivative domination holds
uniformly for both signs, both shifts `ε = 0,1`, and every
`2 + sign.epsilon < t ≤ M`.  No certificate assumption is used. -/
private theorem eventually_derivativeDDE_domination_on_compactRange
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d M : ℝ} (hd : 0 ≤ d) (hM : 3 ≤ M) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (sign : ErrorSign) (ε t : ℝ),
        (ε = 0 ∨ ε = 1) → 2 + sign.epsilon < t → t ≤ M →
        weightedHat H sign t * perturbationSlope D d ε t ≤
          t * H.T sign.opposite (t - 1) := by
  obtain ⟨m, B, hm, hrange⟩ := exists_compactDerivativeRatio_bounds hH hM
  let C : ℝ := (1 + M * d) * (M + 1) ^ d
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  let X : ℝ := max 1 (C / m)
  let D₀ : ℝ := Real.exp X
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD₀ : 1 < D₀ := by
    dsimp [D₀]
    exact Real.one_lt_exp_iff.mpr hX
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD sign ε t hε ht hMt
  have hD1 : 1 < D := hD₀.trans_le hD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hXD : X ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hD1)).2
    simpa [D₀] using hD
  have hCm : C / m ≤ Real.log D := (le_max_right _ _).trans hXD
  have hCle : C ≤ m * Real.log D := by
    simpa [mul_comm] using (div_le_iff₀ hm).mp hCm
  have hslope : perturbationSlope D d ε t ≤ m := by
    have hε0 : 0 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
    have hε1 : ε ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
    have ht1 : 1 ≤ t := by
      cases sign <;> simp [ErrorSign.epsilon] at ht <;> linarith
    have hs := perturbationSlope_le hlog hd ht1 hMt hε0 hε1
    have hfrac : C / Real.log D ≤ m := (div_le_iff₀ hlog).2 (by
      simpa [mul_comm] using hCle)
    exact hs.trans (by simpa [C] using hfrac)
  have ht2 : 2 ≤ t := by
    cases sign <;> simp [ErrorSign.epsilon] at ht <;> linarith
  have hratio := (hrange sign t ⟨ht2, hMt⟩).1
  have hsratio : perturbationSlope D d ε t ≤
      compactDerivativeRatio H sign t := hslope.trans hratio
  have ht0 : 0 < t := by linarith
  have hWpos : 0 < weightedHat H sign t := by
    dsimp [weightedHat]
    exact mul_pos (sq_pos_of_pos ht0) (hH.positive sign t ht0)
  calc
    weightedHat H sign t * perturbationSlope D d ε t ≤
        weightedHat H sign t * compactDerivativeRatio H sign t :=
      mul_le_mul_of_nonneg_left hsratio hWpos.le
    _ = t * H.T sign.opposite (t - 1) := by
      dsimp [compactDerivativeRatio]
      field_simp [ne_of_gt hWpos]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- Exact pointwise derivative domination sufficient for Claim 14.6(i) on one
interval.  Unlike the fixed-`σ` compactness proof, this statement is suitable
for a moving upper endpoint: no threshold depending on that endpoint is chosen. -/
private theorem claim14_6_i_of_explicit_derivative_domination
    {H : Section13HatLayers} {β D d σ : ℝ}
    (hH : Section13HatContract H β)
    (hlog : 0 < Real.log D)
    (hdom : ∀ (sign : ErrorSign) (ε t : ℝ),
      (ε = 0 ∨ ε = 1) → β + sign.epsilon < t → t < σ →
      weightedHat H sign t * perturbationSlope D d ε t ≤
        t * H.T sign.opposite (t - 1)) :
    Claim14_6_MonotoneLambdaPremise H D d σ := by
  unfold Claim14_6_MonotoneLambdaPremise
  rw [hH.betaHat_eq]
  intro sign ε hε
  have hε0 : 0 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
  have hleft : 1 < β + sign.epsilon := by
    have he : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
    linarith [hH.beta_gt_one]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · have hp : ContinuousOn (perturbation D d ε)
        (Icc (β + sign.epsilon) σ) := by
      intro t ht
      have ht0 : 0 < t := (zero_lt_one.trans hleft).trans_le ht.1
      exact (hasDerivAt_perturbation (d := d) hlog
        (add_pos_of_pos_of_nonneg ht0 hε0)).continuousAt.continuousWithinAt
    have hw : ContinuousOn (weightedHat H sign)
        (Icc (β + sign.epsilon) σ) :=
      (continuousOn_id.pow 2).mul ((hH.continuous sign).mono (by
        intro t ht
        exact (zero_lt_one.trans hleft).trans_le ht.1))
    have hfun : lambda H sign D d ε =
        fun x => perturbation D d ε x * weightedHat H sign x := by
      funext x
      exact lambda_eq_perturb_mul_weightedHat H sign D d ε x
    rw [hfun]
    exact hp.mul hw
  · intro t ht
    have htI : t ∈ Icc (β + sign.epsilon) σ := interior_subset ht
    have htstrict : β + sign.epsilon < t := by
      rw [interior_Icc] at ht
      exact ht.1
    have ht0 : 0 < t := (zero_lt_one.trans hleft).trans htstrict
    exact (hasDerivAt_lambda_of_contract hH sign hlog
      (add_pos_of_pos_of_nonneg ht0 hε0) htstrict).differentiableAt.differentiableWithinAt
  · intro t ht
    have htstrict : β + sign.epsilon < t := by
      rw [interior_Icc] at ht
      exact ht.1
    have htupper : t < σ := by
      rw [interior_Icc] at ht
      exact ht.2
    have ht0 : 0 < t := (zero_lt_one.trans hleft).trans htstrict
    have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht0 hε0
    have hp0 : 0 ≤ perturbation D d ε t := by
      apply Real.rpow_nonneg
      have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
      linarith
    rw [(hasDerivAt_lambda_of_contract hH sign hlog hte htstrict).deriv]
    change perturbation D d ε t *
      (weightedHat H sign t * perturbationSlope D d ε t -
        t * H.T sign.opposite (t - 1)) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (sub_nonpos.mpr
      (hdom sign ε t hε htstrict htupper))
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- The source cutoff eventually exceeds every fixed real number. -/
private theorem exists_sourceSigma_fixed_lower_threshold
    (d L : ℝ) (hd : 0 ≤ d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → L ≤ sourceSigma D d := by
  let X : ℝ := max 1 L
  have hX1 : 1 ≤ X := le_max_left _ _
  have hLX : L ≤ X := le_max_right _ _
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  let D₀ : ℝ := Real.exp (Real.exp X)
  have hD₀ : 1 < D₀ := Real.one_lt_exp_iff.mpr (Real.exp_pos X)
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp X)).trans_le hD
  have hlogD : Real.exp X ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hlogD1 : 1 ≤ Real.log D :=
    (Real.one_le_exp hXpos.le).trans hlogD
  have hpow1 : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlogD1
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp X ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : X ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp X]
    exact Real.log_le_log (Real.exp_pos X) hinner
  unfold sourceSigma
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := hXpos.le.trans hll
  calc
    L ≤ X := hLX
    _ ≤ Real.log (Real.log (27 * D)) := hll
    _ ≤ (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1 hll0
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 800000
open BridgeAssembly
namespace CutoffCorrectedRatio
private lemma log_e_mul_pos {s : ℝ} (hs : 3 ≤ s) :
    0 < Real.log (Real.exp 1 * s) := by
  have hs1 : 1 ≤ s := by linarith
  have hsne : s ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hsne, Real.log_exp]
  linarith [Real.log_nonneg hs1]
/-- Cutoff-corrected one-unit estimate for the genuine scalar `DDE(2,1,3)`.
The estimate is derived from the eventual Lemma 10.28 majorant and is not a
field of either input interface. -/
private theorem section10_unitShift_after_cutoff
    {R : ℝ → ℝ} (hDDE : Section10DDEApparatus R 3)
    (Q : CutoffMajorant R) {s : ℝ} (hs : Q.cutoff ≤ s) :
    R s ≤ Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs0 : 0 < s := by linarith
  have hR : 0 < R s := hDDE.positive s (by linarith)
  have hA : 0 < Q.A := zero_lt_one.trans_le Q.one_le_A
  have hlog : 0 < Real.log (Real.exp 1 * s) := log_e_mul_pos (by linarith)
  have hden : 0 < s * Real.log (Real.exp 1 * s) := mul_pos hs0 hlog
  have hmaj := Q.majorizes_log s hs
  have henv := Q.envelope_slope_nonpos s hs
  have hscaled :
      s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s ≤ R (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hmaj hs0.le
    have hm' := mul_le_mul_of_nonneg_right hm hR.le
    nlinarith
  have hraw : s * Real.log (Real.exp 1 * s) * R s ≤ Q.A * R (s - 1) := by
    calc
      s * Real.log (Real.exp 1 * s) * R s =
          Q.A * (s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s) := by
            field_simp [ne_of_gt hA]
      _ ≤ Q.A * R (s - 1) := mul_le_mul_of_nonneg_left hscaled hA.le
  calc
    R s ≤ (Q.A * R (s - 1)) / (s * Real.log (Real.exp 1 * s)) := by
      apply (le_div_iff₀ hden).2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hraw
    _ = Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by ring
end CutoffCorrectedRatio
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext
private lemma source_bridge_K_opposite_rfl
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) :
    (section13_bridgeAtThree hH sign.opposite).K =
      (section13_bridgeAtThree hH sign).K := rfl
private theorem exists_sourceCutoffLogDomination
    {K A d : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    ∃ M : ℝ, SourceCutoffLogDomination K A d M := by
  let C := 2 * (d + 1) * K ^ 2 * A
  have hC : 0 < C := by dsimp [C]; positivity
  let e := min (d / 2) (1 / (4 * C))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hed : e < d := (min_le_left _ _).trans_lt (by linarith)
  have heC : C * e ≤ 1 / 4 := by
    calc
      C * e ≤ C * (1 / (4 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 / 4 := by field_simp
  let q := d - e
  have hq : 0 < q := sub_pos.mpr hed
  let r := 1 / q - 1 / d
  have hr : 0 < r := by
    dsimp [r]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hq (by dsimp [q]; linarith))
  let X := max 2 (max (Real.log 27) ((4 / r) ^ (1 / (r / 2))))
  let M := Real.exp (4 * C + 1)
  have hM : 1 < M := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨D₁, hD₁, hlower⟩ := exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨M, hd, hM, max D₁ (Real.exp X), hD₁.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  refine ⟨hlower D ((le_max_left _ _).trans hD), ?_⟩
  have hDX : Real.exp X ≤ D := (le_max_right _ _).trans hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hDX
  have hX : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).mpr hDX
  let x := Real.log D
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hX
  have hx : 0 < x := by linarith
  have hx27 : Real.log 27 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hxroot : (4 / r) ^ (1 / (r / 2)) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hxpow : 4 / r ≤ x ^ (r / 2) := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) hx.le (by positivity)).mp
    simpa only [one_div] using hxroot
  -- A positive power absorbs the iterated logarithm at the actual source cutoff.
  have hlog : 2 * Real.log x ≤ x ^ r := by
    calc
      2 * Real.log x ≤ 2 * (x ^ (r / 2) / (r / 2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx.le (by positivity)) (by norm_num)
      _ = (4 / r) * x ^ (r / 2) := by ring
      _ ≤ x ^ (r / 2) * x ^ (r / 2) :=
        mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hx.le _)
      _ = x ^ r := by rw [← Real.rpow_add hx]; congr 1; ring
  have hinner : Real.log (27 * D) = Real.log 27 + x :=
    Real.log_mul (by norm_num) hDpos.ne'
  have hinnerpos : 0 < Real.log (27 * D) := by
    rw [hinner]
    exact add_pos (Real.log_pos (by norm_num)) hx
  have hll : Real.log (Real.log (27 * D)) ≤ x ^ r := by
    calc
      Real.log (Real.log (27 * D)) ≤ Real.log (2 * x) :=
        Real.log_le_log hinnerpos (by rw [hinner]; linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
      _ ≤ 2 * Real.log x := by
        have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx2
        linarith
      _ ≤ x ^ r := hlog
  have hsigma : sourceSigma D d ≤ x ^ (1 / q) := by
    calc
      sourceSigma D d ≤ x ^ (1 / d) * x ^ r := by
        simpa only [sourceSigma] using
          mul_le_mul_of_nonneg_left hll (Real.rpow_nonneg hx.le _)
      _ = x ^ (1 / q) := by
        rw [← Real.rpow_add hx]
        congr 1
        dsimp [r]
        ring
  intro t ht hts
  have ht1 : 1 < t := hM.trans_le ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlt : 4 * C + 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlogt : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have htpow : t ^ q ≤ x := by
    have := Real.rpow_le_rpow ht0.le (hts.trans hsigma) hq.le
    simpa only [← Real.rpow_mul hx.le, one_div_mul_cancel hq.ne', Real.rpow_one] using this
  have hratio : t ^ d / Real.log D ≤ t ^ e := by
    apply (div_le_iff₀ hx).mpr
    calc
      t ^ d = t ^ e * t ^ q := by
        rw [← Real.rpow_add ht0]
        congr 1
        dsimp [q]
        ring
      _ ≤ t ^ e * x := mul_le_mul_of_nonneg_left htpow (Real.rpow_nonneg ht0.le _)
  have hte : 1 ≤ t ^ e := Real.one_le_rpow ht1.le he.le
  have hlogratio : Real.log (1 + t ^ d / Real.log D) ≤ Real.log 2 + e * Real.log t := by
    calc
      Real.log (1 + t ^ d / Real.log D) ≤ Real.log (2 * t ^ e) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + e * Real.log t := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht0 e).ne', Real.log_rpow ht0]
  have hC1 : C ≤ Real.log t := by linarith only [hlt, hC]
  have hClog : C * Real.log (1 + t ^ d / Real.log D) ≤ Real.log t := by
    have hce := mul_le_mul_of_nonneg_right heC hlogt
    have hcb := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hC.le
    have hmain := mul_le_mul_of_nonneg_left hlogratio hC.le
    linarith only [hce, hcb, hmain, hlt, hlogt]
  change C * max 1 (Real.log (1 + t ^ d / Real.log D)) ≤ _
  rw [mul_max_of_nonneg _ _ hC.le, mul_one]
  have hmax := max_le hC1 hClog
  rw [Real.log_mul (Real.exp_ne_zero 1) ht0.ne', Real.log_exp]
  exact hmax.trans (le_add_of_nonneg_left zero_le_one)
private theorem proposition131MovingDelayedCurrentRatioOnSource_mono
    {H : Section13HatLayers} (sign : ErrorSign) {d M₀ M : ℝ} (hd : 0 < d)
    (hM : M₀ ≤ M)
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M₀) :
    Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  rcases hratio with ⟨hd', hM₀1, D₀, hD₀, hratio⟩
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨hd', lt_of_lt_of_le hM₀1 hM, max D₀ Ds, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right D₀ Ds).trans hD
  rcases hratio D hD₀D with ⟨hM₀σ, hratioD⟩
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  exact hratioD t (hM.trans hMt) htσ
private theorem exists_ratioOnSource_of_cutoffMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) {d : ℝ} (hd : 0 < d)
    (majorant : CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  let B := section13_bridgeAtThree hH sign
  let Bopp := section13_bridgeAtThree hH sign.opposite
  obtain ⟨Mlog, hlog⟩ :=
    exists_sourceCutoffLogDomination hd B.one_le_K majorant.one_le_A
  rcases hlog with ⟨_, hMlog, Dlog, hDlog, hlogD⟩
  let M : ℝ := max majorant.cutoff Mlog
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  let D₀ : ℝ := max Dlog Ds
  have hM1 : 1 < M := lt_of_lt_of_le hMlog (le_max_right _ _)
  refine ⟨M, hd, hM1, D₀, hDlog.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlogD : Dlog ≤ D := (le_max_left Dlog Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right Dlog Ds).trans hD
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  rcases hlogD D hDlogD with ⟨_, hlogt⟩
  have hcut : majorant.cutoff ≤ t := (le_max_left _ _).trans hMt
  have hMlogt : Mlog ≤ t := (le_max_right _ _).trans hMt
  have ht3 : 3 ≤ t := by
    linarith [majorant.four_le_cutoff, hcut]
  have htm13 : 3 ≤ t - 1 := by
    nlinarith [majorant.four_le_cutoff, hcut]
  have ht0 : 0 < t := by linarith
  have hloget : 0 < Real.log (Real.exp 1 * t) := by
    have ht1 : 1 ≤ t := by linarith
    have htne : t ≠ 0 := ne_of_gt ht0
    rw [Real.log_mul (Real.exp_ne_zero 1) htne, Real.log_exp]
    linarith [Real.log_nonneg ht1]
  have hTopp0 : 0 ≤ H.T sign.opposite (t - 1) := by
    exact (hH.toSection13HatContract.positive sign.opposite (t - 1) (by linarith)).le
  have hratioT :
      H.T sign t ≤
        (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
          H.T sign.opposite (t - 1) := by
    calc
      H.T sign t ≤ B.K * B.Qhat t := B.hat_le t ht3
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) * B.Qhat (t - 1)) := by
              exact mul_le_mul_of_nonneg_left
                (section10_unitShift_after_cutoff B.dde majorant hcut)
                (zero_le_one.trans B.one_le_K)
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) *
              (Bopp.K * H.T sign.opposite (t - 1))) := by
              apply mul_le_mul_of_nonneg_left
              exact mul_le_mul_of_nonneg_left
                (Bopp.Q_le (t - 1) htm13)
                (div_nonneg (zero_le_one.trans majorant.one_le_A)
                  (mul_nonneg ht0.le hloget.le))
              exact zero_le_one.trans B.one_le_K
      _ =
          (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
            H.T sign.opposite (t - 1) := by
              rw [source_bridge_K_opposite_rfl hH sign]
              ring
  have hWbound :
      weightedHat H sign t ≤
        ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
          (t * H.T sign.opposite (t - 1)) := by
    calc
      weightedHat H sign t =
          t ^ 2 * H.T sign t := by rfl
      _ ≤ t ^ 2 *
            (((B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t))) *
              H.T sign.opposite (t - 1)) := by
              exact mul_le_mul_of_nonneg_left hratioT (sq_nonneg t)
      _ =
          ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
            (t * H.T sign.opposite (t - 1)) := by
              field_simp [ne_of_gt ht0, ne_of_gt hloget]
  have hcoef0 :
      0 ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
    have : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) := by
      linarith [le_max_left (1 : ℝ) (Real.log (1 + t ^ d / Real.log D))]
    nlinarith
  have hlogcoef :
      (2 * (d + 1) * B.K ^ 2 * majorant.A *
          max 1 (Real.log (1 + t ^ d / Real.log D))) /
        Real.log (Real.exp 1 * t) ≤ 1 := by
    apply (div_le_iff₀ hloget).2
    simpa using hlogt t hMlogt htσ
  calc
    2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t
        ≤
          2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
            (((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
              (t * H.T sign.opposite (t - 1))) := by
                exact mul_le_mul_of_nonneg_left hWbound hcoef0
    _ =
        (((2 * (d + 1) * B.K ^ 2 * majorant.A *
              max 1 (Real.log (1 + t ^ d / Real.log D))) /
            Real.log (Real.exp 1 * t))) *
          (t * H.T sign.opposite (t - 1)) := by ring
    _ ≤ 1 * (t * H.T sign.opposite (t - 1)) := by
      exact mul_le_mul_of_nonneg_right hlogcoef (mul_nonneg ht0.le hTopp0)
    _ = t * H.T sign.opposite (t - 1) := by ring
private theorem exists_common_ratioOnSource_of_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (majorant : ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, 1 < M ∧ ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  obtain ⟨Mplus, hplus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.plus hd (majorant ErrorSign.plus)
  obtain ⟨Mminus, hminus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.minus hd (majorant ErrorSign.minus)
  let M : ℝ := max Mplus Mminus
  have hM1 : 1 < M := by
    rcases hplus with ⟨_, hplus1, _⟩
    exact lt_of_lt_of_le hplus1 (le_max_left _ _)
  refine ⟨M, hM1, ?_⟩
  intro sign
  cases sign with
  | plus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.plus hd
        (le_max_left _ _) hplus
  | minus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.minus hd
        (le_max_right _ _) hminus
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio
set_option maxHeartbeats 1200000
private lemma corrected_lambda_nonneg
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D d : ℝ} (hD : 1 < D) (sign : ErrorSign) {t : ℝ} (ht : 0 < t) :
    0 ≤ lambda H sign D d 1 t := by
  rw [lambda_eq_perturb_mul_weightedHat]
  apply mul_nonneg
  · apply Real.rpow_nonneg
    have hu : 0 ≤ (t + 1) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hD).le
    linarith
  · exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
/-- The corrected source certificate closes both Claims with the required
`∃ D₀, ∀ D ≥ D₀` quantifier order.  The only extra threshold is elementary: it
makes the perturbation slope small on the fixed T4 interval `[2,4]`. -/
private theorem eventually_claim14_6_i_ii_at_sourceSigma_of_derivativeDDE
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d Δ : ℝ} (hd1 : 1 < d) (hΔ : -1 < Δ)
    (hcert : MovingDerivativeDDECertificateOnSource H d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) := by
  rcases hcert with ⟨Da, hDa, hcert⟩
  let ρ : ℝ := (1 + Δ) / 12
  let C : ℝ := (1 + 4 * d) * 5 ^ d
  have hρ : 0 < ρ := by
    dsimp [ρ]
    have : 0 < 1 + Δ := by linarith
    exact div_pos this (by norm_num)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hfactor : 0 ≤ 1 + 4 * d := by linarith
    exact mul_nonneg hfactor (Real.rpow_nonneg (by norm_num) _)
  let X : ℝ := max 1 (C / ρ)
  let Db : ℝ := Real.exp X
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hDb : 1 < Db := by
    dsimp [Db]
    exact Real.one_lt_exp_iff.mpr hX
  let D₀ : ℝ := max Da Db
  refine ⟨D₀, hDa.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDaD : Da ≤ D := (le_max_left Da Db).trans hD
  have hDbD : Db ≤ D := (le_max_right Da Db).trans hD
  have hD1 : 1 < D := hDa.trans_le hDaD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  rcases hcert D hDaD with ⟨hσ4, hdom⟩
  have hXD : X ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hD1)).2
    simpa [Db] using hDbD
  have hClog : C ≤ ρ * Real.log D := by
    have hCrho : C / ρ ≤ X := le_max_right _ _
    have := hCrho.trans hXD
    simpa [mul_comm] using (div_le_iff₀ hρ).mp this
  have hi : Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) :=
    claim14_6_i_of_explicit_derivative_domination hH hlog hdom
  have hi' := hi
  unfold Claim14_6_MonotoneLambdaPremise at hi'
  rw [hH.betaHat_eq] at hi'
  refine ⟨hi, ?_⟩
  unfold Claim14_6_MonotoneQPremise
  rw [hH.betaHat_eq]
  intro sign
  cases sign with
  | plus =>
      have hshift : AntitoneOn
          (fun t => lambda H ErrorSign.minus D d 1 (t - 1))
          (Ioc (2 + 1) (sourceSigma D d)) := by
        intro x hx y hy hxy
        apply hi' ErrorSign.minus 1 (Or.inr rfl)
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hx.1]
          · linarith [hx.2]
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hy.1]
          · linarith [hy.2]
        · linarith
      apply qD_mul_antitoneOn_of_shifted_lambda H ErrorSign.plus D d Δ hΔ.le
        (S := Ioc (2 + 1) (sourceSigma D d))
      · intro t ht
        change 1 < t
        have ht3 : 3 < t := by norm_num at ht ⊢; exact ht.1
        linarith
      · exact hshift
      · intro t ht
        exact corrected_lambda_nonneg hH hD1 ErrorSign.minus (by linarith [ht.1])
  | minus =>
      have hlargeFixed : (1 + 4 * d) * (4 + 1) ^ d ≤ ρ * Real.log D := by
        norm_num [C] at hClog ⊢
        exact hClog
      have hshortFixed : ρ * (4 * (4 - 1)) ≤ 1 + Δ := by
        dsimp [ρ]
        ring_nf
        exact le_rfl
      have hlow : AntitoneOn
          (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc 2 4) := by
        exact qD_mul_antitoneOn_short_minus
          (H := H) (β := 2) (D := D) (d := d) (Δ := Δ)
          (τ := 4) (σ := 4) (ρ := ρ) hH (by linarith) hΔ.le hρ hlog
          hlargeFixed (by norm_num) (by norm_num) le_rfl hshortFixed
      have hshift : AntitoneOn
          (fun t => lambda H ErrorSign.plus D d 1 (t - 1))
          (Icc 4 (sourceSigma D d)) := by
        intro x hx y hy hxy
        apply hi' ErrorSign.plus 1 (Or.inr rfl)
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hx.1]
          · linarith [hx.2]
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hy.1]
          · linarith [hy.2]
        · linarith
      have hhigh : AntitoneOn
          (fun t => qD H ErrorSign.plus D d Δ t * t)
          (Icc 4 (sourceSigma D d)) := by
        apply qD_mul_antitoneOn_of_shifted_lambda H ErrorSign.minus D d Δ hΔ.le
        · intro t ht
          change 1 < t
          have ht4 : 4 ≤ t := ht.1
          linarith
        · exact hshift
        · intro t ht
          exact corrected_lambda_nonneg hH hD1 ErrorSign.plus (by linarith [ht.1])
      intro x hx y hy hxy
      simp [ErrorSign.epsilon] at hx hy
      by_cases hy4 : y ≤ 4
      · exact hlow ⟨hx.1, hxy.trans hy4⟩ ⟨hy.1, hy4⟩ hxy
      · have h4y : 4 ≤ y := (lt_of_not_ge hy4).le
        by_cases hx4 : x ≤ 4
        · exact (hhigh ⟨le_rfl, hσ4⟩ ⟨h4y, hy.2⟩ h4y).trans
            (hlow ⟨hx.1, hx4⟩ ⟨by norm_num, le_rfl⟩ hx4)
        · exact hhigh ⟨(lt_of_not_ge hx4).le, hx.2⟩ ⟨h4y, hy.2⟩ hxy
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext
private lemma shifted_slope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 1 t ≤
      (d + 1) * Real.log (1 + (t + 1) ^ d / Real.log D) := by
  let u : ℝ := (t + 1) ^ d / Real.log D
  have htp : 0 < t + 1 := by linarith
  have hu0 : 0 ≤ u :=
    div_nonneg (Real.rpow_nonneg htp.le _) hlog.le
  have hb : 0 < 1 + u := by linarith
  have hulog : u / (1 + u) ≤ Real.log (1 + u) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hi
    have heq : u / (1 + u) = 1 - (1 + u)⁻¹ := by
      field_simp [hb.ne']
      ring
    rw [heq]
    linarith
  have hpow : (t + 1) * (t + 1) ^ (d - 1) = (t + 1) ^ d := by
    calc
      (t + 1) * (t + 1) ^ (d - 1) =
          (t + 1) ^ (1 : ℝ) * (t + 1) ^ (d - 1) := by rw [Real.rpow_one]
      _ = (t + 1) ^ ((1 : ℝ) + (d - 1)) :=
        (Real.rpow_add htp _ _).symm
      _ = (t + 1) ^ d := by ring_nf
  have hnum :
      t * (d * (t + 1) ^ (d - 1) / Real.log D) ≤ d * u := by
    have hfac : 0 ≤ d * (t + 1) ^ (d - 1) / Real.log D :=
      div_nonneg (mul_nonneg hd (Real.rpow_nonneg htp.le _)) hlog.le
    calc
      t * (d * (t + 1) ^ (d - 1) / Real.log D) ≤
          (t + 1) * (d * (t + 1) ^ (d - 1) / Real.log D) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hfac
      _ = d * u := by
        dsimp [u]
        rw [show (t + 1) * (d * (t + 1) ^ (d - 1) / Real.log D) =
          d * ((t + 1) * (t + 1) ^ (d - 1)) / Real.log D by ring, hpow]
        ring
  have hterm :
      t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤
        d * (u / (1 + u)) := by
    rw [show d * (u / (1 + u)) = (d * u) / (1 + u) by ring]
    exact (div_le_div_iff_of_pos_right hb).2 hnum
  rw [perturbationSlope]
  change Real.log (1 + u) +
      t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤ _
  calc
    Real.log (1 + u) +
        t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤
      Real.log (1 + u) + d * (u / (1 + u)) := add_le_add_right hterm _
    _ ≤ Real.log (1 + u) + d * Real.log (1 + u) := by gcongr
    _ = (d + 1) * Real.log (1 + u) := by ring
private lemma shifted_log_le_two_max
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hdt : d ≤ t) :
    Real.log (1 + (t + 1) ^ d / Real.log D) ≤
      2 * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
  let z : ℝ := t ^ d / Real.log D
  let r : ℝ := (t + 1) / t
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
  have hrpos : 0 < r := div_pos (by linarith) ht
  have hrone : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ ht).2
    linarith
  have hrform : r = 1 + 1 / t := by
    dsimp [r]
    field_simp [ne_of_gt ht]
  have hlogr : Real.log r ≤ 1 / t := by
    rw [hrform]
    have hp : 0 < 1 + 1 / t := by positivity
    linarith [Real.log_le_sub_one_of_pos hp]
  have hdtdiv : d / t ≤ 1 := (div_le_one ht).2 hdt
  have hdlog : d * Real.log r ≤ 1 := by
    have hd0 : 0 ≤ d := hd.le
    calc
      d * Real.log r ≤ d * (1 / t) := mul_le_mul_of_nonneg_left hlogr hd0
      _ = d / t := by ring
      _ ≤ 1 := hdtdiv
  have hrpow : r ^ d ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hrpos]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hdlog)
  have hpoweq : (t + 1) ^ d = t ^ d * r ^ d := by
    have htr : t * r = t + 1 := by
      dsimp [r]
      field_simp [ne_of_gt ht]
    rw [← Real.mul_rpow ht.le hrpos.le, htr]
  have hu : (t + 1) ^ d / Real.log D ≤ Real.exp 1 * z := by
    rw [hpoweq]
    dsimp [z]
    have htd0 : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
    calc
      (t ^ d * r ^ d) / Real.log D = (t ^ d / Real.log D) * r ^ d := by ring
      _ ≤ (t ^ d / Real.log D) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hrpow htd0
      _ = Real.exp 1 * (t ^ d / Real.log D) := by ring
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hbase :
      1 + (t + 1) ^ d / Real.log D ≤ Real.exp 1 * (1 + z) := by
    calc
      1 + (t + 1) ^ d / Real.log D ≤ 1 + Real.exp 1 * z := by linarith
      _ ≤ Real.exp 1 + Real.exp 1 * z := by linarith
      _ = Real.exp 1 * (1 + z) := by ring
  have hleftpos : 0 < 1 + (t + 1) ^ d / Real.log D := by
    have : 0 ≤ (t + 1) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ t + 1) _) hlog.le
    linarith
  have hlogcmp : Real.log (1 + (t + 1) ^ d / Real.log D) ≤
      1 + Real.log (1 + z) := by
    have hm := Real.strictMonoOn_log.monotoneOn hleftpos
      (mul_pos (Real.exp_pos 1) (by linarith : 0 < 1 + z)) hbase
    rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith : 1 + z ≠ 0), Real.log_exp] at hm
    exact hm
  have hmax1 : 1 ≤ max 1 (Real.log (1 + z)) := le_max_left _ _
  have hmaxlog : Real.log (1 + z) ≤ max 1 (Real.log (1 + z)) := le_max_right _ _
  calc
    Real.log (1 + (t + 1) ^ d / Real.log D) ≤ 1 + Real.log (1 + z) := hlogcmp
    _ ≤ 2 * max 1 (Real.log (1 + z)) := by linarith
    _ = 2 * max 1 (Real.log (1 + t ^ d / Real.log D)) := by rfl
private lemma both_slopes_le_ratio_coefficient
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hdt : d ≤ t) {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    perturbationSlope D d ε t ≤
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
  rcases hε with rfl | rfl
  · have hs : perturbationSlope D d 0 t ≤
        (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
      -- The unshifted logarithmic derivative is the standard `z/(1+z)` estimate.
      let z : ℝ := t ^ d / Real.log D
      have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
      have hb : 0 < 1 + z := by linarith
      have hzlog : z / (1 + z) ≤ Real.log (1 + z) := by
        have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
        rw [Real.log_inv] at hi
        have heq : z / (1 + z) = 1 - (1 + z)⁻¹ := by
          field_simp [hb.ne']
          ring
        rw [heq]
        linarith
      have htpow : t * t ^ (d - 1) = t ^ d := by
        calc
          t * t ^ (d - 1) = t ^ (1 : ℝ) * t ^ (d - 1) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + (d - 1)) := (Real.rpow_add ht _ _).symm
          _ = t ^ d := by ring_nf
      have hterm : t * (d * t ^ (d - 1) / Real.log D) /
          (1 + t ^ d / Real.log D) = d * (z / (1 + z)) := by
        dsimp [z]
        rw [show t * (d * t ^ (d - 1) / Real.log D) =
          d * (t * t ^ (d - 1)) / Real.log D by ring, htpow]
        ring
      rw [perturbationSlope]
      simp only [add_zero]
      rw [hterm]
      calc
        Real.log (1 + z) + d * (z / (1 + z)) ≤
            Real.log (1 + z) + d * Real.log (1 + z) := by gcongr
        _ = (d + 1) * Real.log (1 + z) := by ring
    have hlogmax : Real.log (1 + t ^ d / Real.log D) ≤
        max 1 (Real.log (1 + t ^ d / Real.log D)) := le_max_right _ _
    have hd1 : 0 ≤ d + 1 := by linarith
    calc
      perturbationSlope D d 0 t ≤
          (d + 1) * Real.log (1 + t ^ d / Real.log D) := hs
      _ ≤ (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) :=
        mul_le_mul_of_nonneg_left hlogmax hd1
      _ ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
        have hm0 : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) :=
          zero_le_one.trans (le_max_left _ _)
        nlinarith
  · have hs := shifted_slope_le_log hlog hd.le ht
    have hshift := shifted_log_le_two_max hlog hd ht hdt
    have hd1 : 0 ≤ d + 1 := by linarith
    calc
      perturbationSlope D d 1 t ≤
          (d + 1) * Real.log (1 + (t + 1) ^ d / Real.log D) := hs
      _ ≤ (d + 1) *
          (2 * max 1 (Real.log (1 + t ^ d / Real.log D))) :=
        mul_le_mul_of_nonneg_left hshift hd1
      _ = 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by ring
/-- A single `Qhat` cutoff majorant and Proposition 13.1's delayed/current ratio
absorb the logarithmic derivatives for both `ε = 0` and `ε = 1`, uniformly on
the moving source range.  The proof splits at `(log D)^(1/d)` and keeps the
source upper bound in both branches. -/
private theorem moving_derivativeDDE_largeRange_of_section13HatSourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (Q : CutoffMajorant (section13Qhat H)) :
    ∃ M D₀ : ℝ, 1 < M ∧ 4 ≤ M ∧ 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      M ≤ sourceSigma D d ∧
      ∀ (sign : ErrorSign) (ε t : ℝ), (ε = 0 ∨ ε = 1) →
        M ≤ t → t ≤ sourceSigma D d →
        weightedHat H sign t * perturbationSlope D d ε t ≤
          t * H.T sign.opposite (t - 1) := by
  obtain ⟨M₀, hM₀, hratio₀⟩ :=
    exists_common_ratioOnSource_of_cutoffMajorants hH hd (fun _ => Q)
  let M : ℝ := max M₀ (max 4 d)
  have hM₀M : M₀ ≤ M := le_max_left _ _
  have hM1 : 1 < M := hM₀.trans_le hM₀M
  have hdM : d ≤ M := (le_max_right (4 : ℝ) d).trans (le_max_right M₀ _)
  have hratio : ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
    intro sign
    exact proposition131MovingDelayedCurrentRatioOnSource_mono sign hd hM₀M
      (hratio₀ sign)
  obtain ⟨_, _, Dp, hDp, hratioD⟩ := hratio ErrorSign.plus
  obtain ⟨_, _, Dm, hDm, hratioDm⟩ := hratio ErrorSign.minus
  let D₀ : ℝ := max Dp Dm
  refine ⟨M, D₀, hM1, (le_max_left 4 d).trans (le_max_right M₀ _),
    hDp.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDpD : Dp ≤ D := (le_max_left Dp Dm).trans hD
  have hDmD : Dm ≤ D := (le_max_right Dp Dm).trans hD
  rcases hratioD D hDpD with ⟨hMσp, hp⟩
  rcases hratioDm D hDmD with ⟨hMσm, hm⟩
  refine ⟨hMσp, ?_⟩
  intro sign ε t hε hMt htσ
  have hD1 : 1 < D := hDp.trans_le hDpD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have ht : 0 < t := (zero_lt_one.trans hM1).trans_le hMt
  have hdt : d ≤ t := hdM.trans hMt
  have hW0 : 0 ≤ weightedHat H sign t := by
    exact mul_nonneg (sq_nonneg t) (hH.toSection13HatContract.positive sign t ht).le
  have hslope := both_slopes_le_ratio_coefficient hlog hd ht hdt hε
  have hmul : weightedHat H sign t * perturbationSlope D d ε t ≤
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t := by
    calc
      weightedHat H sign t * perturbationSlope D d ε t ≤
          weightedHat H sign t *
            (2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D))) :=
        mul_le_mul_of_nonneg_left hslope hW0
      _ = 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t := by ring
  by_cases hcut : t ≤ (Real.log D) ^ (1 / d)
  · -- Proposition 13.1, lower source range.
    cases sign with
    | plus => exact hmul.trans (hp t hMt htσ)
    | minus => exact hmul.trans (hm t hMt htσ)
  · -- Proposition 13.1, upper source range; `htσ` is retained explicitly.
    have _habove : (Real.log D) ^ (1 / d) < t := lt_of_not_ge hcut
    cases sign with
    | plus => exact hmul.trans (hp t hMt htσ)
    | minus => exact hmul.trans (hm t hMt htσ)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
open SwitchingPrinciple.SuzukiLemma144KappaOne.BridgeAssembly
open SwitchingPrinciple.SuzukiLemma144KappaOne.CutoffCorrectedRatio
set_option maxHeartbeats 1600000
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
/-- The large source range supplied by Proposition 13.1 and the fixed compact
head supplied by continuity/positivity merge into the corrected pointwise
certificate.  In particular, the certificate is produced here and is not an
assumption of either Claim 14.6 or Case II. -/
private theorem derivativeDDECertificateOnSource_of_singleQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (Q : CutoffMajorant (section13Qhat H)) :
    MovingDerivativeDDECertificateOnSource H d := by
  obtain ⟨M, Dl, hM1, hM4, hDl, hlarge⟩ :=
    moving_derivativeDDE_largeRange_of_section13HatSourceContract hH hd Q
  obtain ⟨Dc, hDc, hcompact⟩ :=
    eventually_derivativeDDE_domination_on_compactRange
      (M := M) hH.toSection13HatContract hd.le (by linarith [hM4])
  let D₀ : ℝ := max Dl Dc
  refine ⟨D₀, hDl.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlD : Dl ≤ D := (le_max_left Dl Dc).trans hD
  have hDcD : Dc ≤ D := (le_max_right Dl Dc).trans hD
  rcases hlarge D hDlD with ⟨hMσ, hlargeD⟩
  refine ⟨hM4.trans hMσ, ?_⟩
  intro sign ε t hε ht htσ
  by_cases htM : t ≤ M
  · exact hcompact D hDcD sign ε t hε ht htM
  · exact hlargeD sign ε t hε (le_of_not_ge htM) htσ.le
end SwitchingPrinciple.SuzukiLemma144KappaOne
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
open SwitchingPrinciple.SuzukiLemma144KappaOne.BridgeAssembly
open SwitchingPrinciple.SuzukiLemma144KappaOne.CutoffCorrectedRatio
set_option maxHeartbeats 1600000
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_eventually_claim14_6_full_internal_at_sourceSigma
    {H : Section13HatLayers} {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) ∧
      (∀ (sign : ErrorSign) (s : ℝ),
        2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s) := by
  let Q : CutoffMajorant (section13Qhat H) :=
    section13Qhat_cutoffMajorant_internal hH
  have hcert : MovingDerivativeDDECertificateOnSource H d :=
    derivativeDDECertificateOnSource_of_singleQhatMajorant hH (by linarith) Q
  obtain ⟨D12, hD12, h12⟩ :=
    eventually_claim14_6_i_ii_at_sourceSigma_of_derivativeDDE
      hH.toSection13HatContract hd1 (by linarith) hcert
  obtain ⟨D3, hD3, h3⟩ :=
    moving_claim14_6_iii_of_section13HatSourceContract
      (d := d) (Δ := Δ) hH (by linarith) hΔ0 hΔ1
  let D₀ : ℝ := max D12 D3
  refine ⟨D₀, hD12.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD12D : D12 ≤ D := (le_max_left D12 D3).trans hD
  have hD3D : D3 ≤ D := (le_max_right D12 D3).trans hD
  exact ⟨(h12 D hD12D).1, (h12 D hD12D).2, h3 D hD3D⟩
