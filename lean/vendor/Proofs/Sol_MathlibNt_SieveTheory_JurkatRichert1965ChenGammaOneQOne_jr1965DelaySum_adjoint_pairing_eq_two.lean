/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelaySum_adjoint_pairing_eq_two`, Prove2Me theorem b1aa0b91-17a1-5fa8-94fe-d2782d8cdc34
  https://prove2.me/theorems/b1aa0b91-17a1-5fa8-94fe-d2782d8cdc34
Submission 551c9831-b64a-4025-890b-f42f9a9277f4 by bm,
  submitted 2026-12-23 07:35 UTC, accepted 2026-12-23 07:37 UTC.
Statement by bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_JurkatRichert1965ChenGammaOneQOne_jr1965DelaySum_adjoint_pairing_eq_two`;
  64 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Batteries.Tactic.OpenPrivate
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_513c72f895f1
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEinEulerTailAsymptotic
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiStandardUpperAdjoint
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiUpperSourcePa_accdf68fd07b
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiUpperSourcePa_e777df89a38b
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

open private einNatKernel gapKernel harmonicKernel from Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEinEulerTailAsymptotic

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
private theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]
private theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))
/-- One more step does not change the solution on the already constructed range. -/
private theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]
private theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih
/-- Any sufficiently advanced finite step computes the global function exactly. -/
private theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm
private theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl
private theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le
private theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
/-- The global integral equation, proved by stabilization, not assumed. -/
private theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]
private theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp
private theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]
private theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)
private theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]
/-- Formula (5.7), for the explicitly constructed pair. -/
private theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith
private theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
private theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu
private theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
private theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true
private theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
private theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
noncomputable section
/-- Integrating the standard upper-adjoint equation on `[1,2]` gives the exact
boundary coefficient used in Suzuki's Proposition 11.8 formula. -/
private theorem integral_upperAdjoint_shift_div_eq_sub
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    (∫ t in (1 : ℝ)..2, p (t + 1) / t) = p 1 - p 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (-p) (p (t + 1) / t) t := by
    intro t ht
    simpa only [neg_div, neg_neg] using (hp t ht).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · change -p 2 - -p 1 = p 1 - p 2
    ring
  · exact hint
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
@[simp] private theorem suzukiEinKernel_zero : suzukiEinKernel 0 = 1 := by
  simp [suzukiEinKernel]
private theorem suzukiEinKernel_of_ne {x : ℝ} (hx : x ≠ 0) :
    suzukiEinKernel x = (1 - Real.exp (-x)) / x := by
  simp [suzukiEinKernel, hx]
/-- The apparent singularity in Suzuki's `Ein` kernel is removable. -/
private theorem continuous_suzukiEinKernel : Continuous suzukiEinKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hderiv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
      simpa using ((hasDerivAt_neg' (0 : ℝ)).exp.const_sub 1)
    simpa [suzukiEinKernel] using hderiv.continuousAt_div
  · rw [suzukiEinKernel, continuousAt_update_of_ne hx]
    fun_prop
/-- Away from the removable point, multiplying the `Ein` kernel by its
argument recovers `1-exp(-x)`. -/
private theorem mul_suzukiEinKernel {x : ℝ} (hx : x ≠ 0) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rw [suzukiEinKernel_of_ne hx]
  field_simp
private theorem mul_suzukiEinKernel_all (x : ℝ) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_suzukiEinKernel hx
/-- The removable kernel is nonnegative on the positive half-line. -/
private theorem suzukiEinKernel_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ suzukiEinKernel x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [suzukiEinKernel_of_ne hx0]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hx
private theorem suzukiEin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ suzukiEin x := by
  unfold suzukiEin
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact suzukiEinKernel_nonneg ht.1
/-- A local calculus package sufficient for all source-faithful downstream
arguments.  Continuity is separated because it is exactly the removable
singularity lemma, independent of the later improper integral. -/
private theorem hasDerivAt_suzukiEin
    {x : ℝ} :
    HasDerivAt suzukiEin (suzukiEinKernel x) x := by
  unfold suzukiEin
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_suzukiEinKernel.intervalIntegrable 0 x)
    (continuous_suzukiEinKernel.stronglyMeasurableAtFilter
      (μ := volume) (l := 𝓝 x)) continuous_suzukiEinKernel.continuousAt
private theorem continuous_suzukiEin : Continuous suzukiEin := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_suzukiEin (x := x)).continuousAt
/-- The source integral defining `r_{1,-1}` is genuinely integrable for every
positive Laplace parameter. -/
private theorem integrableOn_standardUpperAdjoint_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hscale : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u)) 0 hs).mpr (by simpa using hbase)
  apply MeasureTheory.Integrable.mono hscale
  · have hlinear : Continuous (fun x : ℝ => -s * x) :=
      continuous_const.mul continuous_id
    have hcont : Continuous (fun x : ℝ =>
        Real.exp (-s * x - suzukiEin x)) :=
      Real.continuous_exp.comp (hlinear.sub continuous_suzukiEin)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    linarith
/-- Exact finite-interval primitive identity behind
`r_{1,-1}(1)=exp(-γ)`.  This is the earliest normalization node and does not
assume the desired value. -/
private theorem hasDerivAt_mul_exp_neg_suzukiEin
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-suzukiEin y))
      (Real.exp (-x - suzukiEin x)) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hneg : HasDerivAt (fun y : ℝ => Real.exp (-suzukiEin y))
      (Real.exp (-suzukiEin x) * -suzukiEinKernel x) x := by
    simpa only [Pi.neg_apply] using hEin.neg.exp
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hprod := hid.mul hneg
  have heq :
      1 * Real.exp (-suzukiEin x) +
          x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
        Real.exp (-x - suzukiEin x) := by
    rw [show x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
      Real.exp (-suzukiEin x) * -(x * suzukiEinKernel x) by ring,
      mul_suzukiEinKernel_all x]
    rw [show 1 * Real.exp (-suzukiEin x) +
        Real.exp (-suzukiEin x) * -(1 - Real.exp (-x)) =
      Real.exp (-suzukiEin x) * Real.exp (-x) by ring,
      ← Real.exp_add]
    congr 1; ring
  exact hprod.congr_deriv heq
/-- Every finite truncation of the integral defining `r_{1,-1}(1)` is
exactly the Euler--Ein boundary term. -/
private theorem integral_exp_neg_sub_suzukiEin_zero_to (R : ℝ) :
    (∫ x in (0 : ℝ)..R, Real.exp (-x - suzukiEin x)) =
      R * Real.exp (-suzukiEin R) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_mul_exp_neg_suzukiEin x)]
  · simp [suzukiEin]
  · exact (Real.continuous_exp.comp
      ((continuous_neg.sub continuous_suzukiEin))).intervalIntegrable 0 R
/-- Once the classical Euler--Ein tail asymptotic is supplied, the actual
Laplace integral (not a normalized placeholder) has Suzuki's required value. -/
private theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    (htail : SuzukiEinEulerTailAsymptotic) :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x - suzukiEin x)
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      simp only [mem_iUnion, mem_Ioc]
      exact ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro m n hmn x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩
  have hint : IntegrableOn f (Ioi 0) := by
    simpa [f] using
      (integrableOn_standardUpperAdjoint_integrand (s := (1 : ℝ)) zero_lt_one)
  have hlimIntegral : Tendsto
      (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), f x)
      atTop (nhds (∫ x in Ioi (0 : ℝ), f x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (f := f) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono
      (by rwa [hunion])
    simpa only [hunion] using h
  have hfinite (n : ℕ) :
      (∫ x in Ioc (0 : ℝ) (n : ℝ), f x) =
        (n : ℝ) * Real.exp (-suzukiEin n) := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    simpa only [f] using integral_exp_neg_sub_suzukiEin_zero_to (n : ℝ)
  have hlimBoundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-suzukiEin n)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    htail.comp tendsto_natCast_atTop_atTop
  have heqIntegral :
      (∫ x in Ioi (0 : ℝ), f x) =
        Real.exp (-Real.eulerMascheroniConstant) := by
    apply tendsto_nhds_unique hlimIntegral
    exact hlimBoundary.congr' (Filter.Eventually.of_forall fun n => (hfinite n).symm)
  simpa [suzukiStandardUpperAdjoint, f] using heqIntegral
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
private theorem continuous_einNatKernel (n : ℕ) : Continuous (einNatKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - Real.exp (-(n : ℝ) * y)) n 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((((hasDerivAt_id (0 : ℝ)).const_mul (-(n : ℝ))).exp).const_sub 1)
    simpa [einNatKernel] using hderiv.continuousAt_div
  · rw [einNatKernel, continuousAt_update_of_ne hu]
    fun_prop
private theorem continuous_harmonicKernel (n : ℕ) : Continuous (harmonicKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - (1 - y) ^ n) n 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow n).const_sub 1)
    simpa [harmonicKernel] using hderiv.continuousAt_div
  · rw [harmonicKernel, continuousAt_update_of_ne hu]
    fun_prop
private theorem continuous_gapKernel (n : ℕ) : Continuous (gapKernel n) :=
  (continuous_harmonicKernel n).sub (continuous_einNatKernel n)
private theorem suzukiEin_nat_eq_integral_einNatKernel (n : ℕ) :
    suzukiEin n = ∫ u in (0 : ℝ)..1, einNatKernel n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin, einNatKernel]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    suzukiEin (n : ℝ) = (n : ℝ) * ∫ u in (0 : ℝ)..1, suzukiEinKernel (u * (n : ℝ)) := by
      simp [suzukiEin]
    _ = ∫ u in (0 : ℝ)..1, (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ u in (0 : ℝ)..1, einNatKernel n u := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      have hun0 : u * (n : ℝ) ≠ 0 := mul_ne_zero hu0 hn0
      change (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) = einNatKernel n u
      rw [suzukiEinKernel_of_ne hun0]
      simp [einNatKernel, hu0]
      field_simp [hu0, hn0]
private theorem integral_harmonicKernel (n : ℕ) :
    ∫ u in (0 : ℝ)..1, harmonicKernel n u = (harmonic n : ℝ) := by
  calc
    ∫ u in (0 : ℝ)..1, harmonicKernel n u
        = ∫ u in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - u) ^ i := by
            apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
            intro u hu
            have hu0 : u ≠ 0 := ne_of_gt hu.1
            have hneq : 1 - u ≠ (1 : ℝ) := by
              intro h
              apply hu0
              linarith
            simp [harmonicKernel, hu0]
            rw [geom_sum_eq hneq n]
            field_simp [hu0]
            ring
    _ = ∑ i ∈ Finset.range n, ∫ u in (0 : ℝ)..1, (1 - u) ^ i := by
          rw [intervalIntegral.integral_finsetSum]
          intro i hi
          exact ((continuous_const.sub continuous_id).pow i).intervalIntegrable 0 1
    _ = ∑ i ∈ Finset.range n, ((((i + 1 : ℕ) : ℝ)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hsub :
              ∫ u in (0 : ℝ)..1, (1 - u) ^ i = ∫ u in (0 : ℝ)..1, u ^ i := by
            simpa using
              (intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ i)
                (a := (0 : ℝ)) (b := 1) (d := 1))
          rw [hsub]
          simp [div_eq_mul_inv]
    _ = (harmonic n : ℝ) := by
          simp [harmonic]
private theorem harmonic_sub_suzukiEin_eq_integral_gapKernel (n : ℕ) :
    (harmonic n : ℝ) - suzukiEin n = ∫ u in (0 : ℝ)..1, gapKernel n u := by
  have hh : IntervalIntegrable (harmonicKernel n) volume 0 1 :=
    (continuous_harmonicKernel n).intervalIntegrable 0 1
  have he : IntervalIntegrable (einNatKernel n) volume 0 1 :=
    (continuous_einNatKernel n).intervalIntegrable 0 1
  calc
    (harmonic n : ℝ) - suzukiEin n
        = (∫ u in (0 : ℝ)..1, harmonicKernel n u) -
            (∫ u in (0 : ℝ)..1, einNatKernel n u) := by
              rw [integral_harmonicKernel n, suzukiEin_nat_eq_integral_einNatKernel n]
    _ = ∫ u in (0 : ℝ)..1, gapKernel n u := by
          rw [← intervalIntegral.integral_sub hh he]
          rfl
private theorem harmonicKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    harmonicKernel n u = (1 - (1 - u) ^ n) / u := by
  simp [harmonicKernel, hu]
private theorem einNatKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    einNatKernel n u = (1 - Real.exp (-(n : ℝ) * u)) / u := by
  simp [einNatKernel, hu]
private theorem gapKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    gapKernel n u = (Real.exp (-(n : ℝ) * u) - (1 - u) ^ n) / u := by
  rw [gapKernel, harmonicKernel_eq_quotient hu, einNatKernel_eq_quotient hu]
  ring
private theorem gapKernel_nonneg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ gapKernel n u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [gapKernel, harmonicKernel, einNatKernel]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hpow :=
    Real.one_sub_div_pow_le_exp_neg (n := n) (t := (n : ℝ) * u)
      (by nlinarith [hu.2])
  have hmain : (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
    convert hpow using 1
    field_simp [hn0]
    ring
  rw [gapKernel_eq_quotient hu0]
  exact div_nonneg (sub_nonneg.mpr hmain) hu.1
private theorem gapKernel_le_aux {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    gapKernel n u ≤ (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [gapKernel, harmonicKernel, einNatKernel, hn]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hy_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hxy : 1 - u ≤ Real.exp (-u) := by
    simpa using Real.one_sub_le_exp_neg u
  have hxy_nonneg : 0 ≤ Real.exp (-u) - (1 - u) := by linarith
  have hdiff_sq : Real.exp (-u) - (1 - u) ≤ u ^ 2 := by
    have h :=
      Real.abs_exp_sub_one_sub_id_le (x := -u) (by simpa [abs_of_nonneg hu.1] using hu.2)
    have hnonneg : 0 ≤ Real.exp (-u) - 1 - (-u) := by
      linarith [Real.one_sub_le_exp_neg u]
    rw [abs_of_nonneg hnonneg] at h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, pow_two] using h
  let x : ℝ := Real.exp (-u)
  let y : ℝ := 1 - u
  let S : ℝ := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hfactor : x ^ n - y ^ n = (x - y) * S := by
    dsimp [S]
    simpa [x, y, mul_comm] using (geom_sum₂_mul x y n).symm
  have hratio_nonneg : 0 ≤ (x - y) / u := by
    exact div_nonneg (by simpa [x, y] using hxy_nonneg) hu.1
  have hratio_le : (x - y) / u ≤ u := by
    rw [div_le_iff₀ hu_pos]
    simpa [x, y, pow_two] using hdiff_sq
  have hS_nonneg : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact pow_nonneg (by positivity : 0 ≤ x) _
    · exact pow_nonneg (by simpa [y] using hy_nonneg) _
  have hS_le : S ≤ (n : ℝ) * x ^ (n - 1) := by
    calc
      S ≤ ∑ i ∈ Finset.range n, x ^ i * x ^ (n - 1 - i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hyxpow : y ^ (n - 1 - i) ≤ x ^ (n - 1 - i) := by
              exact pow_le_pow_left₀ (by simpa [y] using hy_nonneg)
                (by simpa [x, y] using hxy) _
            exact mul_le_mul_of_nonneg_left hyxpow (pow_nonneg (by positivity : 0 ≤ x) _)
      _ = (n : ℝ) * x ^ (n - 1) := by
            simpa [S, x, mul_comm, mul_left_comm, mul_assoc] using (geom_sum₂_self x n)
  have hxpow : x ^ n = Real.exp (-(n : ℝ) * u) := by
    simp [x, ← Real.exp_nat_mul, mul_comm]
  rw [gapKernel_eq_quotient hu0, ← hxpow]
  change (x ^ n - y ^ n) / u ≤
    (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
  have hquot :
      (x ^ n - y ^ n) / u = ((x - y) / u) * S := by
    rw [hfactor]
    field_simp [hu0]
  rw [hquot]
  calc
    ((x - y) / u) * S ≤ u * S := by
      exact mul_le_mul_of_nonneg_right hratio_le hS_nonneg
    _ ≤ u * ((n : ℝ) * x ^ (n - 1)) := by
      exact mul_le_mul_of_nonneg_left hS_le hu.1
    _ = (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
      simp [x, ← Real.exp_nat_mul, mul_comm, mul_assoc]
private theorem harmonic_sub_suzukiEin_nonneg (n : ℕ) :
    0 ≤ (harmonic n : ℝ) - suzukiEin n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin]
  rw [harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  exact gapKernel_nonneg hn hu
private theorem harmonic_sub_suzukiEin_le (n : ℕ) (hn : 2 ≤ n) :
    (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (n - 1 : ℝ) ^ 2 := by
  rw [harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  have hupperInt :
      IntervalIntegrable (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
        volume 0 1 := by
    have hcont : Continuous (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      have hlin : Continuous (fun u : ℝ => -((n - 1 : ℕ) : ℝ) * u) :=
        continuous_const.mul continuous_id
      exact (continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp hlin)
    exact hcont.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := gapKernel n)
    (g := fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
    zero_le_one
    ((continuous_gapKernel n).intervalIntegrable 0 1)
    hupperInt
    (fun u hu => gapKernel_le_aux (Nat.one_le_of_lt hn) hu)
  refine hmono.trans ?_
  have hpos_nat : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hpos : 0 < (((n - 1 : ℕ) : ℝ)) := by exact_mod_cast hpos_nat
  have h_int :
      ∫ u in (0 : ℝ)..1, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        ≤ ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_measure (volume.restrict_mono_set Ioc_subset_Ioi_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        exact mul_nonneg (mul_nonneg hn_nonneg hu.le) (by positivity))
      (by
        have hbase : IntegrableOn
            (fun x : ℝ => x * Real.exp (-((((n - 1 : ℕ) : ℝ)) * x))) (Ioi 0) := by
          simpa [one_mul, Real.rpow_one, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            mul_assoc, mul_left_comm, mul_comm] using
            (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (b := (((n - 1 : ℕ) : ℝ))) (by norm_num) (by norm_num) hpos)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbase.const_mul (n : ℝ))
  refine h_int.trans ?_
  have h_eq :
      ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        = (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    have hfun :
        (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) =
          fun u : ℝ => (n : ℝ) * (u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      funext u
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    norm_num
  rw [h_eq]
  have hgamma :
      ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2 :=
    by
      simpa using
        (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := (((n - 1 : ℕ) : ℝ)))
          (by positivity) hpos)
  have hgamma' :
      (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (n : ℝ) * ((1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2) := by
    exact congrArg (fun z : ℝ => (n : ℝ) * z) hgamma
  rw [hgamma']
  have hpow : (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) = 1 / (((n - 1 : ℕ) : ℝ)) ^ 2 := by
    have hne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hne]
  have hG : Real.Gamma 2 = 1 := by simp
  rw [hpow, hG]
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    ring
  have hfinal : (n : ℝ) * (1 / (((n - 1 : ℕ) : ℝ)) ^ 2 * 1) = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    rw [hcast]
    ring
  simpa [Nat.cast_sub hn1] using hfinal.le
private theorem tendsto_harmonic_sub_suzukiEin : Tendsto
    (fun n : ℕ => (harmonic n : ℝ) - suzukiEin n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact harmonic_sub_suzukiEin_nonneg n
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hle := harmonic_sub_suzukiEin_le n (by exact_mod_cast hn)
    have hnreal : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hle' : (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := by
      simpa [Nat.cast_sub hn.le] using hle
    have hbound : (n : ℝ) / (((n : ℝ) - 1) ^ 2) ≤ (4 : ℝ) / n := by
      have hgt1 : (1 : ℝ) < n := by exact_mod_cast hn
      have hpos1 : 0 < (n : ℝ) - 1 := by linarith
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnreal
      have hsub0 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hineq : (n : ℝ) ^ 2 ≤ 4 * (((n : ℝ) - 1) ^ 2) := by
        have hge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hfac : 0 ≤ ((n : ℝ) - 2) * (3 * (n : ℝ) - 2) := by
          apply mul_nonneg
          · linarith
          · linarith
        nlinarith
      calc
        (n : ℝ) / (((n : ℝ) - 1) ^ 2)
            = (n : ℝ) ^ 2 / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
                field_simp [hn0]
        _ ≤ (4 * (((n : ℝ) - 1) ^ 2)) / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
              gcongr
        _ = (4 : ℝ) / n := by
              field_simp [hn0, hsub0]
    calc
      (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := hle'
      _ ≤ (4 : ℝ) / n := hbound
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ))
private theorem tendsto_suzukiEin_sub_log_nat :
    Tendsto (fun n : ℕ => suzukiEin n - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hgap : Tendsto (fun n : ℕ => -((harmonic n : ℝ) - suzukiEin n)) atTop (𝓝 0) :=
    by simpa using tendsto_harmonic_sub_suzukiEin.neg
  have hadd : Tendsto
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) + -((harmonic n : ℝ) - suzukiEin n))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using hharm.add hgap
  refine hadd.congr' ?_
  filter_upwards with n
  ring
private theorem tendsto_suzukiEin_sub_log :
    Tendsto (fun x : ℝ => suzukiEin x - Real.log x) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hinterior : interior (Ici (1 : ℝ)) = Ioi 1 := interior_Ici
  have hg_cont : ContinuousOn g (Ici 1) := by
    exact continuous_suzukiEin.continuousOn.sub
      (Real.continuousOn_log.mono fun x hx => (zero_lt_one.trans_le hx).ne')
  have hg_diff : DifferentiableOn ℝ g (interior (Ici (1 : ℝ))) := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    exact ((hasDerivAt_suzukiEin (x := x)).sub
      (Real.hasDerivAt_log hx0)).differentiableAt.differentiableWithinAt
  have hg_deriv_nonpos : ∀ x ∈ interior (Ici (1 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hderiv := (hasDerivAt_suzukiEin (x := x)).sub (Real.hasDerivAt_log hx0)
    have hvalue : suzukiEinKernel x - x⁻¹ = -(Real.exp (-x) / x) := by
      rw [suzukiEinKernel_of_ne hx0]
      field_simp [hx0]
      ring
    have hderiv' : HasDerivAt g (suzukiEinKernel x - x⁻¹) x := by
      simpa [g] using hderiv
    have hderiv_eq : deriv g x = suzukiEinKernel x - x⁻¹ := hderiv'.deriv
    rw [hderiv_eq, hvalue]
    exact neg_nonpos.mpr (div_nonneg (by positivity) hxpos.le)
  have hg_anti : AntitoneOn g (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ)) hg_cont hg_diff hg_deriv_nonpos
  have hupper : Tendsto (fun x : ℝ => g (⌊x⌋₊ : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine (tendsto_suzukiEin_sub_log_nat.comp tendsto_nat_floor_atTop).congr' ?_
    filter_upwards with x
    simp [g]
  have hlower : Tendsto (fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hshift : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
    refine (tendsto_suzukiEin_sub_log_nat.comp hshift).congr' ?_
    filter_upwards with x
    simp [g, Nat.cast_add]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun x : ℝ => g x)
    (g := fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1))
    (h := fun x : ℝ => g (⌊x⌋₊ : ℝ))
    hlower hupper ?_ ?_
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hceil_mem : ((⌊x⌋₊ : ℝ) + 1) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1
      have hfloor_nonneg : 0 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.zero_le ⌊x⌋₊)
      linarith
    have hx_le : x ≤ (⌊x⌋₊ : ℝ) + 1 := by
      exact (Nat.lt_floor_add_one x).le
    exact hg_anti hx_mem hceil_mem hx_le
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hfloor_mem : (⌊x⌋₊ : ℝ) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
      exact_mod_cast (Nat.one_le_floor_iff x).2 hx1.le
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (show 0 ≤ x by linarith)
    exact hg_anti hfloor_mem hx_mem hfloor_le
/-- The classical Euler--Ein tail asymptotic needed to normalize Suzuki's
standard upper adjoint. -/
private theorem suzukiEinEulerTailAsymptotic_proof : SuzukiEinEulerTailAsymptotic := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hg : Tendsto g atTop (𝓝 Real.eulerMascheroniConstant) := tendsto_suzukiEin_sub_log
  have hexp : Tendsto (fun x : ℝ => Real.exp (-g x)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hg.neg
  refine hexp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  simp [g, sub_eq_add_neg, add_comm]
  calc
    Real.exp (Real.log x + -suzukiEin x)
        = Real.exp (Real.log x) * Real.exp (-suzukiEin x) := by rw [Real.exp_add]
    _ = x * Real.exp (-suzukiEin x) := by simp [Real.exp_log hx]
/-- The genuine Laplace adjoint has the required value at `1`, with the
Euler--Ein tail discharged internally rather than supplied as a premise. -/
private theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) :=
  suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    suzukiEinEulerTailAsymptotic_proof
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
/-- The elementary first exponential moment is integrable on the positive
half-line. -/
private theorem integrableOn_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(s * x))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num))
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * (s * x)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u) 0 hs).mpr (by simpa using hgamma)
  have h := hscaled.const_mul s⁻¹
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  field_simp [hs.ne']
/-- A first exponential moment remains integrable after inserting Suzuki's
nonnegative `Ein` weight. -/
private theorem integrableOn_standardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  apply MeasureTheory.Integrable.mono (integrableOn_mul_exp_neg hs)
  · apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change |x * Real.exp (-s * x - suzukiEin x)| ≤ |x * Real.exp (-(s * x))|
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    exact (by
      have hEin := suzukiEin_nonneg (le_of_lt hx)
      linarith)
/-- Differentiation under the defining improper integral, proved by a local
integrable majorant. -/
private theorem hasDerivAt_suzukiStandardUpperAdjoint_integral {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s := by
  let F : ℝ → ℝ → ℝ := fun u x => Real.exp (-u * x - suzukiEin x)
  let F' : ℝ → ℝ → ℝ := fun u x => -x * Real.exp (-u * x - suzukiEin x)
  let bound : ℝ → ℝ := fun x => x * Real.exp (-(s / 2) * x)
  have hs2 : 0 < s / 2 := by positivity
  have hbound : IntegrableOn bound (Ioi 0) := by
    dsimp only [bound]
    convert integrableOn_mul_exp_neg hs2 using 1
    ext x
    congr 2
    ring
  have hnhds : Ici (s / 2) ∈ 𝓝 s := by
    exact mem_of_superset (Ioi_mem_nhds (by linarith : s / 2 < s)) Ioi_subset_Ici_self
  have hmeas : ∀ᶠ u in 𝓝 s,
      AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    filter_upwards with u
    dsimp only [F]
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => Real.exp (-u * x - suzukiEin x)) :=
      Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    exact hc.aestronglyMeasurable
  have hint : Integrable (F s) (volume.restrict (Ioi 0)) := by
    exact integrableOn_standardUpperAdjoint_integrand hs
  have hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) := by
    dsimp only [F']
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => -x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_neg.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  have hderiv : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x
    intro u hu
    dsimp only [F, F']
    have hd := (((hasDerivAt_id u).mul_const x).neg.sub_const (suzukiEin x)).exp
    have hd' : HasDerivAt (fun v : ℝ => Real.exp (-v * x - suzukiEin x))
        (Real.exp (-u * x - suzukiEin x) * (-x)) u := by
      simpa only [Pi.neg_apply, id_eq, one_mul, neg_mul] using hd
    exact hd'.congr_deriv (by ring)
  have hmajor : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro u hu
    change |-x * Real.exp (-u * x - suzukiEin x)| ≤
      x * Real.exp (-(s / 2) * x)
    rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    calc
      -u * x - suzukiEin x ≤ -u * x := by linarith
      _ ≤ -(s / 2) * x := mul_le_mul_of_nonneg_right (neg_le_neg hu) hx.le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (bound := bound) hnhds hmeas hint hF'meas hmajor hbound hderiv).2
  change HasDerivAt (fun u : ℝ =>
    ∫ x : ℝ in Ioi 0, Real.exp (-u * x - suzukiEin x))
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s
  simpa only [F, F'] using h
/-- The exact derivative before identifying the first moment with a delayed
value. -/
private theorem hasDerivAt_suzukiStandardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-(∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x))) s := by
  convert hasDerivAt_suzukiStandardUpperAdjoint_integral hs using 1
  rw [← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring
/-- The finite-interval integration-by-parts identity producing the delay. -/
private theorem hasDerivAt_mul_standardUpperAdjoint_integrand (s x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-s * y - suzukiEin y))
      (Real.exp (-(s + 1) * x - suzukiEin x) -
        s * (x * Real.exp (-s * x - suzukiEin x))) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-s * y - suzukiEin y))
      (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) x := by
    simpa using ((((hasDerivAt_const x s).mul (hasDerivAt_id x)).neg.sub hEin).exp)
  have hprod := (hasDerivAt_id x).mul hexp
  apply hprod.congr_deriv
  change 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) = _
  rw [show 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) =
      -s * (x * Real.exp (-s * x - suzukiEin x)) +
        Real.exp (-s * x - suzukiEin x) * (1 - x * suzukiEinKernel x) by ring,
    mul_suzukiEinKernel_all]
  rw [show Real.exp (-s * x - suzukiEin x) * (1 - (1 - Real.exp (-x))) =
      Real.exp (-s * x - suzukiEin x) * Real.exp (-x) by ring,
    ← Real.exp_add]
  have hexponents : -s * x - suzukiEin x + -x = -(s + 1) * x - suzukiEin x := by ring
  rw [hexponents]
  ring
/-- The `x`-moment of the defining kernel is exactly the shifted adjoint divided
by the Laplace parameter. -/
private theorem standardUpperAdjoint_moment_identity {s : ℝ} (hs : 0 < s) :
    s * (∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x)) =
      suzukiStandardUpperAdjoint (s + 1) := by
  let m : ℝ → ℝ := fun x => x * Real.exp (-s * x - suzukiEin x)
  let q : ℝ → ℝ := fun x => Real.exp (-(s + 1) * x - suzukiEin x)
  have hmint : IntegrableOn m (Ioi 0) := by
    simpa only [m] using integrableOn_standardUpperAdjoint_moment hs
  have hqint : IntegrableOn q (Ioi 0) := by
    have hs1 : 0 < s + 1 := by linarith
    simpa only [q] using integrableOn_standardUpperAdjoint_integrand hs1
  have hfinite (R : ℝ) (hR : 0 ≤ R) :
      s * (∫ x in Ioc (0 : ℝ) R, m x) =
        (∫ x in Ioc (0 : ℝ) R, q x) -
          R * Real.exp (-s * R - suzukiEin R) := by
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ =>
        y * Real.exp (-s * y - suzukiEin y)) (q x - s * m x) x := by
      simpa only [q, m] using hasDerivAt_mul_standardUpperAdjoint_integrand s x
    have hcontq : Continuous q := by
      dsimp only [q]
      exact Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    have hcontm : Continuous m := by
      dsimp only [m]
      exact continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    have hftc : (∫ x in (0 : ℝ)..R, (q x - s * m x)) =
        R * Real.exp (-s * R - suzukiEin R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)]
      · simp [suzukiEin]
      · exact (hcontq.sub (continuous_const.mul hcontm)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_sub (hcontq.intervalIntegrable 0 R)
        ((hcontm.const_mul s).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    rw [← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le hR]
    linarith
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro a b hab x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hab)⟩
  have hm_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), m x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), m x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := m) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hmint)
    simpa only [hunion] using h
  have hq_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), q x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), q x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := q) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hqint)
    simpa only [hunion] using h
  have hexp_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(s * (n : ℝ))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    have h' := h.const_mul s⁻¹
    convert h' using 1
    · funext n
      simp only [Function.comp_apply, pow_one]
      field_simp [hs.ne']
    · simp
  have hboundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-s * (n : ℝ) - suzukiEin (n : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      positivity
    · intro n
      have hEin : 0 ≤ suzukiEin (n : ℝ) := suzukiEin_nonneg (Nat.cast_nonneg n)
      have hle : -s * (n : ℝ) - suzukiEin (n : ℝ) ≤ -(s * (n : ℝ)) := by
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg n)
    · simpa only [neg_mul] using hexp_lim
  have hl := hm_lim.const_mul s
  have hr := hq_lim.sub hboundary
  change s * (∫ x in Ioi (0 : ℝ), m x) = ∫ x in Ioi (0 : ℝ), q x
  apply tendsto_nhds_unique hl
  have hr' := hr.congr' (by
    filter_upwards with n
    exact (hfinite n (Nat.cast_nonneg n)).symm)
  simpa only [sub_zero] using hr'
/-- Suzuki's standard upper adjoint satisfies its adjoint differential--delay
equation on the positive half-line. -/
private theorem suzukiStandardUpperAdjoint_hasDerivAt_dde {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s := by
  have h := hasDerivAt_suzukiStandardUpperAdjoint_moment hs
  apply h.congr_deriv
  have hm := standardUpperAdjoint_moment_identity hs
  rw [neg_div]
  congr 1
  exact (eq_div_iff hs.ne').2 (by simpa [mul_comm] using hm)
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
/-- Pairing conservation from a forward integral DDE.  The one-sided derivative
at `2` is extracted from the integral equation, so no derivative of `P` is
assumed at the switching point. -/
private theorem upperSourcePairing_eq_of_integralDDE
    {P p : ℝ → ℝ}
    (hP : ContinuousOn P (Ici (1 : ℝ)))
    (hDDE : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * P b - a * P a = ∫ t in a..b, P (t - 1))
    (hp : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (-p (s + 1) / s) s)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    upperSourcePairingFor P p y = upperSourcePairingFor P p x := by
  let F : ℝ → ℝ := fun s => s * P s
  let g : ℝ → ℝ := fun t => p (t + 1) * P t
  let G : ℝ → ℝ := fun u => ∫ t in (1 : ℝ)..u, g t
  have hP_Icc (a b : ℝ) (ha : 1 ≤ a) : ContinuousOn P (Icc a b) :=
    hP.mono (fun t ht => ha.trans ht.1)
  have hpOn : ContinuousOn p (Ici (2 : ℝ)) := by
    intro s hs
    exact (hp s hs).continuousAt.continuousWithinAt
  have hgOn : ContinuousOn g (Ici (1 : ℝ)) := by
    apply ContinuousOn.mul
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        simp only [mem_Ici] at ht ⊢
        linarith)
    · exact hP
  have hF_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt F (P (z - 1)) (Ici z) z := by
    have hshift : ContinuousWithinAt (fun t => P (t - 1)) (Ioi z) z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (Ici z) :=
        hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ici] at ht ⊢
          linarith)
      exact (hc z (by simp)).mono Ioi_subset_Ici_self
    have hint : IntervalIntegrable (fun t => P (t - 1)) volume z z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (uIcc z z) := by
        apply hP.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        simp only [uIcc_self, mem_singleton_iff] at ht
        subst t
        simp only [Pi.sub_apply, id_eq, mem_Ici]
        linarith
      exact hc.intervalIntegrable
    have hInt : HasDerivWithinAt
        (fun u => ∫ t in z..u, P (t - 1)) (P (z - 1)) (Ici z) z :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ioi] at ht
          simp only [Pi.sub_apply, id_eq, mem_Ici]
          linarith)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi z)
        hshift
    have hmodel := (hasDerivWithinAt_const (x := z) (c := F z) (s := Ici z)).add hInt
    rw [zero_add] at hmodel
    apply hmodel.congr
    · intro u hu
      have hd := hDDE z u hz hu
      dsimp only [F]
      change u * P u = z * P z + ∫ t in z..u, P (t - 1)
      rw [← hd]
      ring
    · simp
  have hG_right (z : ℝ) (hz : 1 ≤ z) :
      HasDerivWithinAt G (g z) (Ici z) z := by
    have hgz : ContinuousOn g (Ici z) := hgOn.mono (by
      intro t ht
      simp only [mem_Ici] at ht ⊢
      linarith)
    have hint : IntervalIntegrable g volume 1 z :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le hz] at ht
        exact ht.1)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hgz.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi z)
      ((hgz z (by simp)).mono Ioi_subset_Ici_self)
  have hwindow_eq (s : ℝ) (hs2 : 2 ≤ s) :
      G s - G (s - 1) = ∫ t in (s - 1)..s, g t := by
    dsimp only [G]
    have h1 : IntervalIntegrable g volume 1 (s - 1) :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith [hs2] : (1 : ℝ) ≤ s - 1)] at ht
        exact ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable g volume (s - 1) s :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
        exact (show (1 : ℝ) ≤ t by linarith [hs2, ht.1]))).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hpair_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt (upperSourcePairingFor P p) 0 (Ici z) z := by
    have hpz : HasDerivWithinAt p (-p (z + 1) / z) (Ici z) z :=
      (hp z hz).hasDerivWithinAt
    have hfirst := hpz.mul (hF_right z hz)
    have hGz := hG_right z (by linarith)
    have hshift : HasDerivWithinAt (fun s : ℝ => s - 1) 1 (Ici z) z :=
      (hasDerivAt_id z).sub_const 1 |>.hasDerivWithinAt
    have hGshift0 := (hG_right (z - 1) (by linarith)).comp z hshift (by
      intro s hs
      simp only [mem_Ici] at hs ⊢
      linarith)
    rw [mul_one] at hGshift0
    change HasDerivWithinAt (fun s => G (s - 1)) (g (z - 1)) (Ici z) z at hGshift0
    have hwindow := hGz.sub hGshift0
    have hwindow' := hwindow.congr
      (fun s hs => (hwindow_eq s (hz.trans hs)).symm) (hwindow_eq z hz).symm
    have hraw := hfirst.add hwindow'
    have hz0 : z ≠ 0 := by linarith
    have hzero :
        (-p (z + 1) / z) * F z + p z * P (z - 1) +
          (g z - g (z - 1)) = 0 := by
      dsimp only [F, g]
      field_simp
      ring
    have hout := hraw.congr_deriv hzero
    apply hout.congr
    · intro s hs
      unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    · unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
  have hpair_cont : ContinuousOn (upperSourcePairingFor P p) (Icc x y) := by
    have hpI : ContinuousOn p (Icc x y) := hpOn.mono (by
      intro s hs
      exact hx.trans hs.1)
    have hPI : ContinuousOn P (Icc x y) := hP_Icc x y (by linarith)
    have hfirst : ContinuousOn (fun s => p s * (s * P s)) (Icc x y) :=
      hpI.mul (continuousOn_id.mul hPI)
    have hGI : ContinuousOn G (Icc (1 : ℝ) y) := by
      have hint : IntervalIntegrable g volume 1 y :=
        (hgOn.mono (by
          intro t ht
          rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ y)] at ht
          exact ht.1)).intervalIntegrable
      simpa only [G, uIcc_of_le (show (1 : ℝ) ≤ y by linarith)] using
        (intervalIntegral.continuousOn_primitive_interval'
          (a := (1 : ℝ)) (b₁ := (1 : ℝ)) (b₂ := y) hint left_mem_uIcc)
    have hGs : ContinuousOn G (Icc x y) := hGI.mono (by
      intro s hs
      exact ⟨by linarith [hx, hs.1], hs.2⟩)
    have hGshift : ContinuousOn (fun s => G (s - 1)) (Icc x y) :=
      hGI.comp (continuousOn_id.sub continuousOn_const) (by
        intro s hs
        exact ⟨by linarith [hx, hs.1], by linarith [hs.2]⟩)
    have hsum := hfirst.add (hGs.sub hGshift)
    apply hsum.congr
    intro s hs
    have hs2 : 2 ≤ s := hx.trans hs.1
    unfold upperSourcePairingFor
    rw [show s * p s * P s = p s * (s * P s) by ring]
    change p s * (s * P s) + (∫ t in (s - 1)..s, g t) =
      p s * (s * P s) + (G s - G (s - 1))
    rw [hwindow_eq s hs2]
  have hconst := constant_of_has_deriv_right_zero hpair_cont (fun z hz =>
    hpair_right z (hx.trans hz.1))
  exact hconst y ⟨hxy, le_rfl⟩
end
end MathlibNt.SieveTheory
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
private theorem continuousOn_jr1965DelaySum :
    ContinuousOn jr1965DelaySum (Ici 1) :=
  (continuousOn_jr1965F.add continuousOn_jr1965f).mono
    (fun u hu => by
      change 0 < u
      have hu' : 1 ≤ u := hu
      linarith)
private theorem jr1965DelaySum_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965DelaySum u = jr1965DelayConstant / u := by
  simp only [jr1965DelaySum, jr1965F_initial hu, jr1965f_initial hu,
    add_zero, jr1965DelayConstant]
private theorem jr1965DelaySum_integral_recurrence (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    b * jr1965DelaySum b - a * jr1965DelaySum a =
      ∫ t in a..b, jr1965DelaySum (t - 1) := by
  have hshift : MapsTo (fun t : ℝ => t - 1) (uIcc a b) (Ioi 0) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    change 0 < t - 1
    linarith only [ha, ht.1]
  have hiF : IntervalIntegrable (fun t => jr1965F (t - 1)) volume a b :=
    (continuousOn_jr1965F.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  have hif : IntervalIntegrable (fun t => jr1965f (t - 1)) volume a b :=
    (continuousOn_jr1965f.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  simp only [jr1965DelaySum, intervalIntegral.integral_add hiF hif]
  linarith [jr1965F_integral_recurrence ha hab, jr1965f_integral_recurrence ha hab]
private theorem jr1965DelaySum_adjoint_pairing_two :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint 2 = 2 := by
  have hpos : ∀ t ∈ uIcc (1 : ℝ) 2, 0 < t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    linarith only [ht.1]
  have hpcont : ContinuousOn suzukiStandardUpperAdjoint (Ioi 0) :=
    fun _ hs => (suzukiStandardUpperAdjoint_hasDerivAt_dde hs).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply hpcont.comp (continuousOn_id.add continuousOn_const)
      intro t ht
      exact add_pos (hpos t ht) zero_lt_one
    · exact continuousOn_id
    · intro t ht
      exact (hpos t ht).ne'
  have heval := integral_upperAdjoint_shift_div_eq_sub
    (p := suzukiStandardUpperAdjoint)
    (fun t ht => suzukiStandardUpperAdjoint_hasDerivAt_dde (hpos t ht)) hint
  have hi :
      (∫ t in (1 : ℝ)..2, suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) =
        jr1965DelayConstant * (suzukiStandardUpperAdjoint 1 -
          suzukiStandardUpperAdjoint 2) := by
    rw [← heval, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    dsimp only
    rw [jr1965DelaySum_initial ht.2]
    ring
  unfold upperSourcePairingFor
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hi, jr1965DelaySum_initial le_rfl]
  calc
    _ = jr1965DelayConstant * suzukiStandardUpperAdjoint 1 := by ring
    _ = 2 := by
      rw [suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional,
        jr1965DelayConstant, mul_assoc, ← Real.exp_add]
      simp
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

open Set Filter MeasureTheory
open scoped Topology
open MathlibNt
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_JurkatRichert1965ChenGammaOneQOne_jr1965DelaySum_adjoint_pairing_eq_two {u : ℝ} (hu : 2 ≤ u) :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint u = 2 := by
  rw [upperSourcePairing_eq_of_integralDDE continuousOn_jr1965DelaySum
    jr1965DelaySum_integral_recurrence
    (fun s hs => suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith))
    (x := 2) le_rfl hu]
  exact jr1965DelaySum_adjoint_pairing_two
