/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`, Prove2Me theorem f8f7f93e-3964-5727-abb8-c6b5c1d6bb5a
  https://prove2.me/theorems/f8f7f93e-3964-5727-abb8-c6b5c1d6bb5a
Submission 9eca0f31-e148-49ff-ae6c-2994d0bc5804 by bm,
  submitted 2026-12-23 07:56 UTC, accepted 2026-12-23 07:57 UTC.
Statement by bm, published 2026-12-23 07:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget`;
  96 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_AnalyticNumberTheory_Sieve_LinearSieve
import Definitions.Def_TPB_MathlibNt_SieveTheory_LiLiuPrereqWFAnalytic
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_2bed13f567bd
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_513c72f895f1
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_5aa6d262269e
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_d36fb6a14b81
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiContinuousLow_f7587c37abe1
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PairingZero
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Choose.Basic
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
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Theorems.Thm_MathlibNt_SieveTheory_JurkatRichert1965ChenGammaOneQOne_jr1965CommonLimit_eq_one
import Theorems.Thm_MathlibNt_SieveTheory_LiLiuPrereqWF_SmallRosser_jr_errorEnvelope_le_exp
import Theorems.Thm_MathlibNt_SieveTheory_continuousLowerFactor_eq_jr1965f
import Theorems.Thm_MathlibNt_SieveTheory_exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source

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
private theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv
/-- The literal weighted differential equation (5.6) away from the endpoint. -/
private theorem hasDerivAt_mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * delayFunction A b x)
      (delayFunction A (!b) (u - 1)) u := by
  apply (hasDerivAt_delayWeight A b hu).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact mul_delayFunction A b (by linarith)
private theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))
private theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))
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
private theorem hasDerivAt_mul_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965F x) (jr1965f (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant false hu
private theorem hasDerivAt_mul_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965f x) (jr1965F (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant true hu
private theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
private theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le
/-- The first extended upper formula, Jurkat--Richert (5.8). -/
private theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
private theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)
private theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]
private theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring
/-- The renewal identity, including its initial endpoint. -/
private theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith
private theorem exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ x ∈ Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]
/-- Strict positivity of the weighted difference, by its renewal identity. -/
private theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith
/-- The strict gap (5.11), for the constructed pair and positive normalization. -/
private theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)
private theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu
/-- The unweighted differential equation on the open delay range. -/
private theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp
private theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu
private theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu
private theorem hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le
private theorem jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)
private theorem jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Ioc 0 c)) : MonotoneOn jr1965f (Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))
/-- The delayed lower function stays strictly below the current upper function.
At a first failure, the upper function is decreasing up to that point, hence the
lower one is increasing, contradicting the strict upper/lower gap. -/
private theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Icc 3 u) := by
    have included : Icc (3:ℝ) u ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le (by norm_num) hx.1
    apply (continuousOn_jr1965F.mono included).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith
/-- The upper function is decreasing on the entire positive half-line. -/
private theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Ioi 0) := by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy
/-- The lower function is increasing on the entire positive half-line. -/
private theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy
private theorem jr1965F_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant := by
  have h := antitoneOn_jr1965F (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num : (1 : ℝ) ≤ 2), jr1965DelayConstant] using h
private theorem jr1965f_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965DelayConstant :=
  (jr1965f_lt_jr1965F (lt_of_lt_of_le zero_lt_one hu)).le.trans
    (jr1965F_le_delayConstant hu)
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
private theorem antitone_delayDifference {A : ℝ} (hA : 0 < A) :
    Antitone (delayDifference A) := by
  have hanti : AntitoneOn (delayDifference A) (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (continuous_delayDifference A).continuousOn
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      exact (hasDerivAt_delayDifference A hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      rw [(hasDerivAt_delayDifference A hu).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (delayDifference_pos hA _).le) (by linarith)
  intro u v huv
  by_cases hu : 2 ≤ u
  · exact hanti hu (hu.trans huv) huv
  · by_cases hv : v ≤ 2
    · rw [delayDifference_initial A hv, delayDifference_initial A (lt_of_not_ge hu).le]
    · have h := hanti (show (2 : ℝ) ∈ Ici 2 by norm_num)
        (show v ∈ Ici 2 from (lt_of_not_ge hv).le) (lt_of_not_ge hv).le
      rw [delayDifference_initial A (lt_of_not_ge hu).le]
      simpa only [delayDifference_initial A le_rfl] using h
/-- The renewal average is bounded by its left endpoint. -/
private theorem mul_delayDifference_le_previous {A u : ℝ} (hA : 0 < A) (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u ≤ delayDifference A (u - 1) := by
  rw [delayDifference_renewal A hu]
  calc
    _ ≤ ∫ _t in (u - 1)..u, delayDifference A (u - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_delayDifference A).intervalIntegrable _ _)
        (intervalIntegrable_const)
      intro t ht
      exact antitone_delayDifference hA ht.1
    _ = delayDifference A (u - 1) := by simp
private theorem antitoneOn_exp_mul_delayDifference {A : ℝ} (hA : 0 < A) :
    AntitoneOn (fun u => Real.exp u * delayDifference A u) (Ici 2) := by
  have hd (u : ℝ) (hu : 2 < u) :
      HasDerivAt (fun u => Real.exp u * delayDifference A u)
        (Real.exp u * delayDifference A u +
          Real.exp u * (-delayDifference A (u - 1) / (u - 1))) u :=
    (Real.hasDerivAt_exp u).mul (hasDerivAt_delayDifference A hu)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (Real.continuous_exp.mul (continuous_delayDifference A)).continuousOn
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    change deriv (fun u => Real.exp u * delayDifference A u) u ≤ 0
    rw [(hd u hu).deriv]
    have h : delayDifference A u ≤ delayDifference A (u - 1) / (u - 1) :=
      (le_div_iff₀ (show 0 < u - 1 by linarith)).2
      (by simpa [mul_comm] using mul_delayDifference_le_previous hA hu.le)
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rw [neg_div]
    nlinarith
private theorem delayDifference_le_exp {A u : ℝ} (hA : 0 < A) :
    delayDifference A u ≤ A * Real.exp 2 * Real.exp (-u) := by
  by_cases hu2 : 2 ≤ u
  · have h := antitoneOn_exp_mul_delayDifference hA
      (show (2 : ℝ) ∈ Ici 2 by norm_num) hu2 hu2
    dsimp only at h
    rw [delayDifference_initial A le_rfl] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    have heq : Real.exp u * delayDifference A u * Real.exp (-u) =
        delayDifference A u := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    rw [heq] at h'
    simpa only [mul_comm (Real.exp 2) A] using h'
  · rw [delayDifference_initial A (lt_of_not_ge hu2).le, mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hA.le
      (Real.one_le_exp_iff.mpr (by linarith))
/-- One constant controls the upper/lower gap on the entire source range. -/
private theorem jr1965F_sub_jr1965f_le_exp {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u - jr1965f u ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  have hA : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hgap : jr1965F u - jr1965f u = delayDifference jr1965DelayConstant u / u := by
    simp [jr1965F, jr1965f, delayFunction, delayDifference, sub_div]
  rw [hgap]
  exact (div_le_self (delayDifference_pos hA u).le hu).trans
    (delayDifference_le_exp hA)
private theorem bddAbove_jr1965f_image : BddAbove (jr1965f '' Ici 1) :=
  ⟨jr1965DelayConstant, by
    rintro _ ⟨u, hu, rfl⟩
    exact jr1965f_le_delayConstant hu⟩
private theorem jr1965f_le_commonLimit {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965CommonLimit :=
  le_csSup bddAbove_jr1965f_image ⟨u, hu, rfl⟩
private theorem commonLimit_le_jr1965F {u : ℝ} (hu : 1 ≤ u) :
    jr1965CommonLimit ≤ jr1965F u := by
  unfold jr1965CommonLimit
  apply csSup_le (s := jr1965f '' Ici 1) ⟨jr1965f 1, 1, by norm_num, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  change 1 ≤ t at ht
  rcases le_total t u with h | h
  · exact (monotoneOn_jr1965f (by change 0 < t; linarith)
      (by change 0 < u; linarith) h).trans
      (jr1965f_lt_jr1965F (by linarith)).le
  · exact (jr1965f_lt_jr1965F (by linarith : 0 < t)).le.trans
      (antitoneOn_jr1965F (by change 0 < u; linarith)
        (by change 0 < t; linarith) h)
private theorem abs_jr1965F_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (commonLimit_le_jr1965F hu))]
  exact (sub_le_sub_left (jr1965f_le_commonLimit hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)
private theorem abs_jr1965f_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (jr1965f_le_commonLimit hu)), neg_sub]
  exact (sub_le_sub_right (commonLimit_le_jr1965F hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
private theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)
private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
private theorem lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [if_pos hbase, if_pos hins, if_pos heven, if_neg hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [if_neg hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [if_pos hbase, if_neg heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [if_neg hbase, if_neg hins]
      norm_num
private theorem sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))
private theorem lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]
/-- The `BoundingSieve.mainSum` of the explicit lower Rosser coefficient is
exactly its finite subset density sum.  This is the first finite transport edge
from Suzuki's Rosser--Iwaniec coefficient to the density recursion. -/
private theorem mainSum_lowerRosserWeight_eq_setDensitySum
    (S : BoundingSieve) (D : ℕ) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D S.prodPrimes.primeFactors := by
  unfold BoundingSieve.mainSum lowerRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hdiv : s.prod id ∣ S.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hprime : ∀ p ∈ s, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [lowerRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv, hpf]
/-- The explicit lower Rosser weight is an unconditional finite lower-Möbius
certificate for a squarefree prime product whose prime factors lie below the
level. -/
private theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
  · rw [if_neg hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))
end MathlibNt.SieveTheory.LinearSieve
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple
open SuzukiFiniteContinuousLayers
private theorem suzukiVProduct_pos (S : BoundingSieve) (z : ℝ) :
    0 < suzukiVProduct S z := by
  unfold suzukiVProduct
  apply Finset.prod_pos
  intro p hp
  have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
end SwitchingPrinciple
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Finset
open scoped Classical
/-- The actual shape of the source's moving endpoint, with `d = 12`. -/
private theorem moving_range_of_power_budget {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s)
    (hbudget : s ^ 13 ≤ Real.log R) (hlog : Real.exp 1 ≤ Real.log R) :
    s ≤ (Real.log R) ^ (1 / 12 : ℝ) * Real.log (Real.log (27 * R)) := by
  have hs0 : 0 ≤ s := by linarith
  have hpow : s ^ 12 ≤ s ^ 13 := by
    simpa only [mul_one, ← pow_succ] using
      mul_le_mul_of_nonneg_left hs (pow_nonneg hs0 12)
  have hroot := Real.rpow_le_rpow (pow_nonneg hs0 12) (hpow.trans hbudget)
    (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_natCast_mul hs0 12 (1 / 12)] at hroot
  norm_num at hroot
  have hlog27 : Real.log R ≤ Real.log (27 * R) :=
    Real.log_le_log hR (by linarith)
  have hloglog : 1 ≤ Real.log (Real.log (27 * R)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (hlog.trans hlog27)
    simpa only [Real.log_exp] using hh
  exact hroot.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hloglog
      (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hlog).le _))
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The Euler product multiplying both base-one brackets is nonnegative. -/
private theorem suzukiVProduct_nonneg (S : BoundingSieve) (x : ℝ) :
    0 ≤ suzukiVProduct S x := by
  exact (suzukiVProduct_pos S x).le
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open LinearSieve
namespace SwitchingPrinciple
/-- If every supported prime is below the natural cutoff, Suzuki's filtered
carrier is exactly the complete prime-factor carrier of the sieve. -/
private theorem suzukiSupportedBelow_eq_primeFactors_of_all_lt
    (S : BoundingSieve) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    suzukiSupportedBelow S z = S.prodPrimes.primeFactors := by
  apply Finset.filter_eq_self.mpr
  intro p hp
  exact hz p hp
/-- Under the corresponding real cutoff hypothesis, Suzuki's `V(z)` is exactly
the Euler product used by `BoundingSieve`. -/
private theorem suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    (S : BoundingSieve) {z : ℝ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) :
    suzukiVProduct S z =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
  unfold suzukiVProduct AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  rw [Finset.filter_eq_self.mpr hz]
/-- The existing divisor/powerset identity for lower Rosser weights, transported
to Suzuki's supported-below carrier. -/
private theorem mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt
    (S : BoundingSieve) (D : ℕ) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  rw [suzukiSupportedBelow_eq_primeFactors_of_all_lt S hz]
  exact mainSum_lowerRosserWeight_eq_setDensitySum S D
/-- Production bundle: when all prime factors lie both below Suzuki's cutoff and
below the Rosser level, the Suzuki density and Euler product are literally the
`BoundingSieve` main sum and sieve product, and the same finite coefficient has
the required lower-Möbius certificate. -/
private theorem suzukiDensityProduct_lowerRosserWeight_exact_bridge
    (S : BoundingSieve) (D z : ℕ)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z)
    (hD : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
        lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) ∧
      suzukiVProduct S (z : ℝ) =
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ∧
      IsLowerRosserCertificate S.prodPrimes D := by
  refine ⟨mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hz, ?_, ?_⟩
  · apply suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    intro p hp
    exact_mod_cast hz p hp
  · exact lowerRosserWeight_certificate S.prodPrimes_squarefree
      S.prodPrimes_ne_zero hD
end SwitchingPrinciple
end MathlibNt.SieveTheory
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
private theorem abs_jr1965F_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965F_sub_commonLimit_le_exp hu
private theorem abs_jr1965f_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965f_sub_commonLimit_le_exp hu
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
noncomputable section
open Set Filter
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem delayConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity
private theorem jr1965HatPlus_eq {s : ℝ} (hs : 1 < s) :
    jr1965HatPlus s =
      (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s) := by
  unfold jr1965HatPlus
  split_ifs with h
  · rw [jr1965F_eq_of_le_three h, jr1965f_initial (by linarith)]
    change 1 / s ^ 2 =
      (jr1965DelayConstant / s - 0) / (jr1965DelayConstant * s)
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < s by linarith)]
    ring
  · rfl
private theorem jr1965HatMinus_eq {s : ℝ} (hs : 2 ≤ s) :
    jr1965HatMinus s =
      (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s) := by
  unfold jr1965HatMinus
  split_ifs with h
  · have he : s = 2 := le_antisymm h hs
    subst s
    rw [jr1965f_initial (by norm_num), jr1965F_eq_of_le_three (by norm_num)]
    change 2 / (2 : ℝ) ^ 2 =
      (jr1965DelayConstant / (2 - 1) - 0) / (jr1965DelayConstant * 2)
    field_simp [ne_of_gt delayConstant_pos]
    ring
  · rfl
private theorem jr1965HatPlus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatPlus s := by
  unfold jr1965HatPlus
  split_ifs with h
  · positivity
  · exact div_pos (sub_pos.mpr (jr1965f_sub_one_lt_jr1965F (by linarith)))
      (mul_pos delayConstant_pos hs)
private theorem jr1965HatMinus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatMinus s := by
  unfold jr1965HatMinus
  split_ifs with h
  · positivity
  · apply div_pos _ (mul_pos delayConstant_pos hs)
    exact sub_pos.mpr ((jr1965f_lt_jr1965F hs).trans_le
      (antitoneOn_jr1965F (by change 0 < s - 1; linarith) hs (by linarith)))
private theorem continuousOn_hat_piecewise {b c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici b)) (he : c / b ^ 2 = g b) :
    ContinuousOn (fun s : ℝ => if s ≤ b then c / s ^ 2 else g s) (Ioi 0) := by
  apply ContinuousOn.if
  · intro x hx
    have hxb : x = b := by
      have : x ∈ frontier (Iic b) := hx.2
      simpa only [frontier_Iic, mem_singleton_iff] using this
    simpa [hxb] using he
  · exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt hx))).mono inter_subset_left
  · apply hg.mono
    intro x hx
    have : x ∈ closure (Ioi b) := by
      convert hx.2 using 2
      ext a
      simp
    simpa only [closure_Ioi, mem_Ici] using this
private theorem continuousOn_jr1965HatPlus : ContinuousOn jr1965HatPlus (Ioi 0) := by
  apply continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply (continuousOn_jr1965F.mono (fun x hx => by
        change 0 < x; change 3 ≤ x at hx; linarith)).sub
      exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
        (fun x hx => by change 0 < x - 1; change 3 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt delayConstant_pos) (by
        change 3 ≤ x at hx; linarith)
  · simpa [jr1965HatPlus] using (jr1965HatPlus_eq (s := 3) (by norm_num))
private theorem continuousOn_jr1965HatMinus : ContinuousOn jr1965HatMinus (Ioi 0) := by
  apply continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply ContinuousOn.sub
      · exact continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
          (fun x hx => by change 0 < x - 1; change 2 ≤ x at hx; linarith)
      · exact continuousOn_jr1965f.mono (fun x hx => by
          change 0 < x; change 2 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt delayConstant_pos) (by
        change 2 ≤ x at hx; linarith)
  · simpa [jr1965HatMinus] using (jr1965HatMinus_eq (s := 2) (by norm_num))
private theorem hasDerivAt_jr1965F_hat {s : ℝ} (hs : 0 < s) :
    HasDerivAt jr1965F (-jr1965DelayConstant * jr1965HatPlus s) s := by
  by_cases h : 2 < s
  · rw [jr1965HatPlus_eq (by linarith)]
    apply (hasDerivAt_jr1965F h).congr_deriv
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt hs]
    ring
  · have hd := (hasDerivAt_const s jr1965DelayConstant).div
      (hasDerivAt_id s) (ne_of_gt hs)
    have he : jr1965F =ᶠ[𝓝 s] (fun x : ℝ => jr1965DelayConstant / x) := by
      filter_upwards [eventually_lt_nhds (show s < 3 by linarith)] with x hx
      exact jr1965F_eq_of_le_three hx.le
    apply (hd.congr_of_eventuallyEq he).congr_deriv
    simp only [jr1965HatPlus, if_pos (show s ≤ 3 by linarith), id_eq]
    ring
private theorem hasDerivAt_jr1965f_hat {s : ℝ} (hs : 2 < s) :
    HasDerivAt jr1965f (jr1965DelayConstant * jr1965HatMinus s) s := by
  rw [jr1965HatMinus_eq hs.le]
  apply (hasDerivAt_jr1965f hs).congr_deriv
  field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < s by linarith)]
private theorem hasDerivAt_weighted_jr1965HatPlus {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatPlus x)
      (-s * jr1965HatMinus (s - 1)) s := by
  have hdF := hasDerivAt_mul_jr1965F (show 2 < s by linarith)
  have hdf := (hasDerivAt_jr1965f_hat (show 2 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hd := (hdF.sub ((hasDerivAt_id s).mul hdf)).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatPlus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F x - x * jr1965f (x - 1)) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds (show 1 < s by linarith)] with x hx
    rw [jr1965HatPlus_eq hx]
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt delayConstant_pos]
  ring
private theorem hasDerivAt_weighted_jr1965HatMinus {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatMinus x)
      (-s * jr1965HatPlus (s - 1)) s := by
  have hdF := (hasDerivAt_jr1965F_hat (show 0 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hdf := hasDerivAt_mul_jr1965f hs
  have hd := (((hasDerivAt_id s).mul hdF).sub hdf).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatMinus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F (x - 1) - x * jr1965f x) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds hs] with x hx
    rw [jr1965HatMinus_eq hx.le]
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt delayConstant_pos]
  ring
private theorem abs_delay_sub_shift_le {g h : ℝ → ℝ}
    (hg : ∀ u, 1 ≤ u →
      |g u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    (hh : ∀ u, 1 ≤ u →
      |h u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    {s : ℝ} (hs : 2 ≤ s) :
    |g s - h (s - 1)| ≤
      jr1965DelayConstant * (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  calc
    |g s - h (s - 1)| = |(g s - 1) - (h (s - 1) - 1)| := by congr 1; ring
    _ ≤ |g s - 1| + |h (s - 1) - 1| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (g s - 1) 0 (h (s - 1) - 1))
    _ ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
        jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) :=
      add_le_add (hg s (by linarith)) (hh (s - 1) (by linarith))
    _ = _ := by
      rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
      ring
private theorem div_delay_exp_bound {n s : ℝ} (hs : 2 ≤ s)
    (hn : |n| ≤ jr1965DelayConstant *
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :
    |n / (jr1965DelayConstant * s)| ≤
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  have hC : 0 ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by positivity
  rw [abs_div, abs_of_pos (mul_pos delayConstant_pos (by linarith))]
  apply (div_le_iff₀ (mul_pos delayConstant_pos (by linarith))).2
  calc
    |n| ≤ jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :=
      hn.trans_eq (by ring)
    _ ≤ (jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s))) *
        s := le_mul_of_one_le_right (mul_nonneg delayConstant_pos.le hC) (by linarith)
    _ = _ := by ring
private theorem abs_jr1965HatPlus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatPlus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatPlus_eq (by linarith)]
  exact div_delay_exp_bound hs (abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu) hs)
private theorem abs_jr1965HatMinus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatMinus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatMinus_eq hs]
  apply div_delay_exp_bound hs
  rw [abs_sub_comm]
  exact abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu) hs
private theorem jr1965Section13HatLayers_exponentialDecay :
    Section13HatExponentialDecay jr1965Section13HatLayers := by
  intro sign
  refine ⟨Real.exp 2 * (1 + Real.exp 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  cases sign
  · exact abs_jr1965HatPlus_le_exp hs
  · exact abs_jr1965HatMinus_le_exp hs
private theorem tendsto_weighted_jr1965Section13HatLayers (sign : ErrorSign) :
    Tendsto (weightedHat jr1965Section13HatLayers sign) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := jr1965Section13HatLayers_exponentialDecay sign
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, weightedHat, abs_mul, abs_of_nonneg (sq_nonneg s)]
  calc
    s ^ 2 * |jr1965Section13HatLayers.T sign s| ≤
        s ^ 2 * (C * Real.exp (-s)) := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
    _ = C * (s ^ 2 * Real.exp (-s)) := by ring
/-- Unconditional witness of all of Suzuki's source requirements (T1)--(T5). -/
private theorem jr1965Section13HatSourceContract :
    Section13HatSourceContract jr1965Section13HatLayers where
  betaHat_eq := rfl
  beta_gt_one := by norm_num
  continuous := by
    intro sign
    cases sign
    · exact continuousOn_jr1965HatPlus
    · exact continuousOn_jr1965HatMinus
  positive := by
    intro sign s hs
    cases sign
    · exact jr1965HatPlus_pos hs
    · exact jr1965HatMinus_pos hs
  initial_plus := by
    intro s hs hs3
    change s ^ 2 * jr1965HatPlus s = 2 - 1
    rw [jr1965HatPlus, if_pos (show s ≤ 3 by linarith)]
    field_simp
    norm_num
  initial_minus := by
    intro s hs hs2
    change s ^ 2 * jr1965HatMinus s = 2
    rw [jr1965HatMinus, if_pos hs2]
    field_simp
  dde := by
    intro sign s hs
    cases sign
    · exact hasDerivAt_weighted_jr1965HatPlus (by norm_num [ErrorSign.epsilon] at hs ⊢; exact hs)
    · exact hasDerivAt_weighted_jr1965HatMinus (by simpa [ErrorSign.epsilon] using hs)
  weighted_tendsto_zero := tendsto_weighted_jr1965Section13HatLayers
  t5 := jr1965Section13HatLayers_exponentialDecay
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Classical
namespace JR
end JR
private theorem jrHatDecayConstant_pos : 0 < jrHatDecayConstant := by
  unfold jrHatDecayConstant
  positivity
private theorem sourceParameters_twelve_third_five :
    SuzukiClaim145SourceParameters 12 (1 / 3) 5 := by
  constructor <;> norm_num
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end

set_option autoImplicit false
set_option warningAsError true
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
open JurkatRichert1965ChenGammaOneQOne LiLiuPrereqWF.SmallRosser

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      ∀ (D : ℕ) (z : ℝ), 2 ≤ D → 1 < z →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      let t := Real.log (D : ℝ) / Real.log z
      2 ≤ t → t ^ 13 ≤ Real.log (D : ℝ) →
      Real.exp 1 ≤ Real.log (D : ℝ) →
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (jr1965f t - A * Real.exp (Real.sqrt K) *
          (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ))) ≤
      S.mainSum (lowerRosserWeight S.prodPrimes D) := by
  obtain ⟨Cmin, _hmin, hsource⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract
      sourceParameters_twelve_third_five
  obtain ⟨_C145, _Clow, C, _h145, _hlow, hC, hsource⟩ := hsource Cmin le_rfl
  refine ⟨C * Real.exp 1 * jrHatDecayConstant,
    mul_pos (mul_pos (by linarith) (Real.exp_pos 1)) jrHatDecayConstant_pos, ?_⟩
  intro S K hK hlocal D z hD hz hprimes t ht hbudget hlog
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  have hD0 : (0 : ℝ) < D := by linarith
  have hz0 : 0 < z := by linarith
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have ht0 : 0 < t := by linarith
  have hroot : (D : ℝ) ^ (1 / t) = z := by
    rw [Real.rpow_def_of_pos hD0]
    have he : Real.log (D : ℝ) * (1 / t) = Real.log z := by
      dsimp [t]
      field_simp
    rw [he, Real.exp_log hz0]
  have hzD : z ≤ (D : ℝ) := by
    apply (Real.log_le_log_iff hz0 hD0).mp
    have hmul : 2 * Real.log z ≤ Real.log (D : ℝ) :=
      (le_div_iff₀ hlogz).mp ht
    linarith
  have hceil : 2 ≤ ⌈(D : ℝ) ^ (1 / t)⌉₊ := by
    rw [hroot]
    have hc : 1 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hz)
    omega
  have hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / t)⌉₊ := by
    intro p hp
    rw [hroot]
    exact Nat.lt_ceil.mpr (hprimes p hp)
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact_mod_cast (hprimes p hp).trans_le hzD
  have hsigma : t ≤ sourceSigma (D : ℝ) 12 :=
    moving_range_of_power_budget hD0 (by linarith) hbudget hlog
  have hraw := hsource S K hK hlocal D hD t ht hsigma hceil
  dsimp only at hraw
  rw [continuousLowerFactor_eq_jr1965f ht] at hraw
  let n := 2 * ((suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / t)⌉₊).card + 1)
  have henv : errorEnvelope jr1965Section13HatLayers n (D : ℝ) 12 t ≤
      Real.exp 1 * jrHatDecayConstant := by
    apply (jr_errorEnvelope_le_exp n ht hbudget).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
    calc
      jrHatDecayConstant * Real.exp (-t) ≤ jrHatDecayConstant * 1 :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by linarith)) jrHatDecayConstant_pos.le
      _ = jrHatDecayConstant := mul_one _
  have herr : C * Real.exp (Real.sqrt K) *
      errorEnvelope jr1965Section13HatLayers n (D : ℝ) 12 t *
      (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
      (C * Real.exp 1 * jrHatDecayConstant) * Real.exp (Real.sqrt K) *
      (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    calc
      _ ≤ C * Real.exp (Real.sqrt K) * (Real.exp 1 * jrHatDecayConstant) *
          (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left henv
            (mul_nonneg (by linarith) (Real.exp_pos _).le))
          (Real.rpow_nonneg hlogD.le _)
      _ = _ := by ring
  obtain ⟨hmain, hEuler, _hcert⟩ :=
    suzukiDensityProduct_lowerRosserWeight_exact_bridge S D
      ⌈(D : ℝ) ^ (1 / t)⌉₊ hcut hlevel
  rw [hmain, ← hEuler]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left herr (jr1965f t))
    (suzukiVProduct_nonneg S _)).trans hraw
