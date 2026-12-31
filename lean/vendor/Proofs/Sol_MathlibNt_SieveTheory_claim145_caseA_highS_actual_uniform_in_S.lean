/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.claim145_caseA_highS_actual_uniform_in_S`, Prove2Me theorem 9fba15d7-4425-597b-9889-19a51a0baa33
  https://prove2.me/theorems/9fba15d7-4425-597b-9889-19a51a0baa33
Submission 58ee217c-84b9-4ff0-8b08-7f3c4d01ed25 by bm,
  submitted 2026-12-23 07:39 UTC, accepted 2026-12-23 07:41 UTC.
Statement by bm, published 2026-12-23 07:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_claim145_caseA_highS_actual_uniform_in_S`;
  38 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiQu_92830bf53f1e
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Small_96c9f1e1084a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Sourc_53c6a420d106
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022CanonicalKernel
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022Down_8571b545bdfb
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma143FullTail
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition1023Phase
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition131iiLowerFinal
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition13_33aebe9a8060
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13BridgeAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PQBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PairingComparison
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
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
import Mathlib.Topology.Order.ProjIcc
import Theorems.Thm_MathlibNt_SieveTheory_suzukiLemma14_3_le_claim145Scale_of_scalar_at

section
open Filter
namespace MathlibNt.Analysis
/-- A fixed scalar multiple of any real log power is eventually below any
positive power, with the threshold selected before the varying real input. -/
private theorem eventually_const_mul_log_rpow_le_rpow (C b : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ b ≤ x ^ a := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b ha).const_mul_left C).eventuallyLE,
    eventually_ge_atTop (0 : ℝ)] with x h hx
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx a)] using h)
end MathlibNt.Analysis
end

section
open Set Filter Topology
namespace Section10CanonicalXi
set_option autoImplicit false
set_option maxHeartbeats 800000
private lemma one_lt_of_exp_two_le {s : ℝ} (hs : Real.exp 2 ≤ s) : 1 < s :=
  (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs
private lemma xiSlope_ge_half {s : ℝ} (hs : Real.exp 2 ≤ s) : s / 2 ≤ xiSlope s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := one_lt_of_exp_two_le hs
  have hx2 : 2 < xi s := two_lt_xi hs
  rw [xiSlope_eq hs1]
  apply (le_div_iff₀ (by linarith : 0 < xi s)).2
  nlinarith
private lemma xi_deriv_le_two_div {s : ℝ} (hs : Real.exp 2 ≤ s) :
    deriv xi s ≤ 2 / s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := one_lt_of_exp_two_le hs
  rw [xi_deriv hs1]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (xiSlope_pos hs1) hspos).2
  nlinarith [xiSlope_ge_half hs]
end Section10CanonicalXi
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
set_option autoImplicit false
set_option maxHeartbeats 800000
open Section10CanonicalXi
private lemma lowerPhase_continuousOn {s₀ b c : ℝ} (hs₀ : 0 ≤ s₀) :
    ContinuousOn (lowerPhase b c) (Ici s₀) := by
  have hxi : Continuous (fun t : ℝ => xi (t / b)) :=
    xi_continuous.comp (continuous_id.div_const b)
  have hprimitive : Continuous (fun s : ℝ => ∫ t in b..s, xi (t / b)) :=
    intervalIntegral.continuous_primitive
      (fun a d => hxi.intervalIntegrable a d) b
  have harg : Continuous (fun s : ℝ => s + Real.exp 1) :=
    continuous_id.add continuous_const
  intro s hs
  have hne : s + Real.exp 1 ≠ 0 := by
    have : 0 < s + Real.exp 1 := add_pos_of_nonneg_of_pos (hs₀.trans hs) (Real.exp_pos 1)
    exact ne_of_gt this
  exact hprimitive.continuousAt.add
    ((harg.continuousAt.log hne).const_mul c) |>.continuousWithinAt
private lemma lowerWeighted_continuousOn {f : ℝ → ℝ} {s₀ b c : ℝ}
    (hs₀ : 0 ≤ s₀) (hf : ContinuousOn f (Ici s₀)) :
    ContinuousOn (lowerWeighted f b c) (Ici s₀) := by
  exact hf.mul ((Real.continuous_exp.comp_continuousOn
    (lowerPhase_continuousOn hs₀)))
/-- Abstract topological core of Suzuki's least-downward-crossing argument.
The `hboost` premise is the strict one-step estimate (10.38), not a barrier
conclusion or a pre-packaged first-crossing exclusion. -/
private lemma least_downward_crossing
    {g : ℝ → ℝ} {S L : ℝ}
    (hcont : ContinuousOn g (Ici (S - 1)))
    (hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t)
    (hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s) :
    ∀ s, S ≤ s → L < g s := by
  intro x hx
  by_contra hnot
  have hxL : g x ≤ L := le_of_not_gt hnot
  have hGS : L < g S := hboost S le_rfl hinit
  have hcont_Icc (y : ℝ) : ContinuousOn g (Icc S y) :=
    hcont.mono (fun u hu => (sub_le_self S zero_le_one).trans hu.1)
  have hcross : ∃ z ∈ Icc S x, g z = L := by
    have himage := intermediate_value_Icc' hx (hcont_Icc x)
    have hLI : L ∈ Icc (g x) (g S) := ⟨hxL, hGS.le⟩
    rcases himage hLI with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  let B : Set ℝ := Icc S x ∩ g ⁻¹' {L}
  have hBne : B.Nonempty := by
    rcases hcross with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  have hBclosed : IsClosed B :=
    (hcont_Icc x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hBcompact : IsCompact B :=
    isCompact_Icc.of_isClosed_subset hBclosed inter_subset_left
  obtain ⟨z, hzleast⟩ := hBcompact.exists_isLeast hBne
  have hzB := hzleast.1
  have hzS : S ≤ z := hzB.1.1
  have hzg : g z = L := hzB.2
  have hwindow : ∀ t ∈ Icc (z - 1) z, L ≤ g t := by
    intro t ht
    by_cases htS : t < S
    · exact hinit t ⟨by linarith [ht.1, hzS], le_of_lt htS⟩
    · have htS' : S ≤ t := le_of_not_gt htS
      by_cases htz : t = z
      · subst t
        exact hzg.ge
      · have htz' : t < z := lt_of_le_of_ne ht.2 htz
        by_contra htbad
        have htbad' : g t < L := lt_of_not_ge htbad
        have himage := intermediate_value_Icc' htS' (hcont_Icc t)
        have hLI : L ∈ Icc (g t) (g S) := ⟨htbad'.le, hGS.le⟩
        rcases himage hLI with ⟨y, hy, hyeq⟩
        have hyB : y ∈ B :=
          ⟨⟨hy.1, hy.2.trans (ht.2.trans hzB.1.2)⟩, hyeq⟩
        have hzy := hzleast.2 hyB
        linarith [hy.2]
  exact (not_lt_of_ge hzg.le) (hboost z hzS hwindow)
end Section10Lemma1022
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10CanonicalXi
set_option autoImplicit false
set_option maxHeartbeats 800000
private lemma xi_monotone : Monotone xi := by
  intro a b hab
  change ((etaOrderIso.symm ⟨max a 1, le_max_right a 1⟩ : Ici (0 : ℝ)) : ℝ) ≤
    ((etaOrderIso.symm ⟨max b 1, le_max_right b 1⟩ : Ici (0 : ℝ)) : ℝ)
  exact etaOrderIso.symm.monotone (max_le_max hab le_rfl)
private lemma xi_sub_two_log_antitone :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici phaseThreshold) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici phaseThreshold)
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs))).const_mul 2 |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := lt_trans (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs
    exact ((xi_hasDerivAt (lt_trans (by
      dsimp [phaseThreshold]
      exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).differentiableAt.sub
        ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : phaseThreshold ≤ s := hs.le
    have hspos : 0 < s := lt_of_lt_of_le (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs'
    have hs0 : s ≠ 0 := ne_of_gt hspos
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      have hd := ((xi_hasDerivAt (lt_trans (by
        dsimp [phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).sub
          ((Real.hasDerivAt_log hs0).const_mul 2)).deriv
      have hfun : (xi - fun u : ℝ => 2 * Real.log u) =
          (fun u : ℝ => xi u - 2 * Real.log u) := by
        funext u
        rfl
      have hd' : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
          (xiSlope s)⁻¹ - 2 * s⁻¹ := by
        rw [← hfun]
        exact hd
      rw [hd', ← xi_deriv (lt_trans (by
        dsimp [phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)]
      field_simp [hs0]
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')
private lemma xi_le_two_log_add {s : ℝ} (hs : phaseThreshold ≤ s) :
    xi s ≤ xi phaseThreshold + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone (show phaseThreshold ∈ Ici phaseThreshold by simp)
    (show s ∈ Ici phaseThreshold from hs) hs
  have hlogA : Real.log phaseThreshold = 2 := by
    dsimp [phaseThreshold]
    rw [Real.log_exp]
  simp only at h
  rw [hlogA] at h
  linarith
private lemma phaseLogConstant_gt_one : 1 < phaseLogConstant := by
  have hA1 : 1 < phaseThreshold := by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hx : 0 < xi phaseThreshold := xi_pos hA1
  dsimp [phaseLogConstant]
  linarith
/-- Pointwise coarse phase estimate obtained from the canonical equation, not assumed. -/
private lemma xi_le_coarse_phase {s : ℝ} (hs : phaseThreshold ≤ s) :
    xi s ≤ Real.log s + Real.log (Real.log (3 * s)) +
      Real.log phaseLogConstant := by
  have hspos : 0 < s := lt_of_lt_of_le (by
    dsimp [phaseThreshold]
    exact Real.exp_pos 2) hs
  have hs1 : 1 < s := lt_of_lt_of_le (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hlogs : 2 ≤ Real.log s := by
    rw [← Real.exp_log hspos] at hs
    dsimp [phaseThreshold] at hs
    exact Real.exp_le_exp.mp hs
  have h3spos : 0 < 3 * s := mul_pos (by norm_num) hspos
  have hlogmono : Real.log s ≤ Real.log (3 * s) :=
    Real.strictMonoOn_log.monotoneOn hspos h3spos (by nlinarith)
  have hlog3s : 1 < Real.log (3 * s) := lt_of_lt_of_le (by norm_num) hlogs |>.trans_le hlogmono
  have hxA0 : 0 ≤ xi phaseThreshold := (xi_pos (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hinv : 1 / s ≤ 1 := (div_le_one hspos).2 (by linarith)
  have hxi := xi_le_two_log_add hs
  have hprod : xi phaseThreshold + 2 * Real.log s + 1 ≤
      phaseLogConstant * Real.log (3 * s) := by
    dsimp [phaseLogConstant]
    nlinarith [mul_nonneg hxA0 (sub_nonneg.mpr hlog3s.le)]
  have harg : xi s + 1 / s ≤ phaseLogConstant * Real.log (3 * s) := by
    linarith
  have hargpos : 0 < xi s + 1 / s := add_pos (xi_pos hs1) (by positivity)
  have hLpos : 0 < phaseLogConstant := lt_trans (by norm_num) phaseLogConstant_gt_one
  have hlogpos : 0 < Real.log (3 * s) := lt_trans (by norm_num) hlog3s
  have hlogarg : Real.log (xi s + 1 / s) ≤
      Real.log (phaseLogConstant * Real.log (3 * s)) :=
    Real.strictMonoOn_log.monotoneOn hargpos (mul_pos hLpos hlogpos) harg
  have heq : Real.exp (xi s) = s * (xi s + 1 / s) := by
    calc
      Real.exp (xi s) = s * xi s + 1 := by linarith [xi_equation hs1]
      _ = s * (xi s + 1 / s) := by field_simp [ne_of_gt hspos]
  have hlogeq := congrArg Real.log heq
  rw [Real.log_exp, Real.log_mul (ne_of_gt hspos) (ne_of_gt hargpos)] at hlogeq
  rw [Real.log_mul (ne_of_gt hLpos) (ne_of_gt hlogpos)] at hlogarg
  linarith
private lemma coarse_phase_uniform_on_Icc {s t : ℝ} (hs : phaseThreshold ≤ s)
    (ht : t ∈ Icc 1 s) :
    xi t ≤ Real.log s + Real.log (Real.log (3 * s)) + phaseConstant := by
  have hxA0 : 0 ≤ xi phaseThreshold := (xi_pos (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hbound := (xi_monotone ht.2).trans (xi_le_coarse_phase hs)
  dsimp [phaseConstant]
  linarith
end Section10CanonicalXi
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple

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
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
set_option autoImplicit false
set_option maxHeartbeats 800000
open Section10CanonicalXi
/-- Concavity of `log`, in the endpoint form used in (10.34)--(10.36). -/
private lemma log_sub_log_ge_endpoint_slope {t s : ℝ}
    (ht : 0 < t + Real.exp 1) (hts : t ≤ s) :
    (s - t) / (s + Real.exp 1) ≤
      Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1) := by
  have hs : 0 < s + Real.exp 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt hs)] at h
  have hratio :
      (t + Real.exp 1) / (s + Real.exp 1) - 1 =
        -((s - t) / (s + Real.exp 1)) := by
    field_simp [ne_of_gt hs]
    ring
  rw [hratio] at h
  linarith
/-- Exact elementary integral underlying the passage from (10.36) to (10.37). -/
private lemma integral_exp_endpoint (A s : ℝ) (hA : A ≠ 0) :
    (∫ t in s - 1..s, Real.exp (A * (s - t))) =
      (Real.exp A - 1) / A := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => Real.exp (A * u)) s]
  have hderiv : ∀ u ∈ uIcc (s - s) (s - (s - 1)),
      HasDerivAt (fun v : ℝ => Real.exp (A * v) / A)
        (Real.exp (A * u)) u := by
    intro u _
    apply (((hasDerivAt_const u A).mul (hasDerivAt_id u)).exp.div_const A).congr_deriv
    simp only [Pi.mul_apply, id_eq, zero_mul, zero_add]
    field_simp [hA]
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (A * u)) volume
      (s - s) (s - (s - 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  field_simp [hA]
/-- Pointwise canonical phase increment.  This is the rigorous endpoint-slope
version of (10.34)--(10.36), with no phase-expansion premise. -/
private lemma lowerPhase_increment_ge {c s t : ℝ}
    (hc : 0 ≤ c) (hs : Real.exp 1 + 2 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t) ≤
      lowerPhase 1 c s - lowerPhase 1 c t := by
  have htpos : 0 < t + Real.exp 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith [ht.1]
  have hlog := log_sub_log_ge_endpoint_slope htpos ht.2
  have hxiInt_t : IntervalIntegrable xi volume 1 t :=
    xi_continuous.intervalIntegrable 1 t
  have hxiInt_ts : IntervalIntegrable xi volume t s :=
    xi_continuous.intervalIntegrable t s
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxiInt_t hxiInt_ts
  have hsplit :
      (∫ u in (1 : ℝ)..s, xi u) - (∫ u in (1 : ℝ)..t, xi u) =
        ∫ u in t..s, xi u := by linarith
  have hconstInt : IntervalIntegrable (fun _ : ℝ => xi (s - 1)) volume t s :=
    continuous_const.intervalIntegrable t s
  have hmono : (s - t) * xi (s - 1) ≤ ∫ u in t..s, xi u := by
    have hi := intervalIntegral.integral_mono_on ht.2 hconstInt hxiInt_ts (by
      intro u hu
      exact xi_monotone (le_trans ht.1 hu.1))
    simpa [intervalIntegral.integral_const, mul_comm] using hi
  simp only [lowerPhase, div_one]
  have hclog := mul_le_mul_of_nonneg_left hlog hc
  calc
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t)
        ≤ (∫ u in t..s, xi u) +
            c * (Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1)) := by
              have hcoeff : c / (s + Real.exp 1) * (s - t) =
                  c * ((s - t) / (s + Real.exp 1)) := by ring
              rw [hcoeff]
              exact add_le_add (by simpa [mul_comm] using hmono) hclog
    _ = (∫ u in (1 : ℝ)..s, xi u) + c * Real.log (s + Real.exp 1) -
          ((∫ u in (1 : ℝ)..t, xi u) + c * Real.log (t + Real.exp 1)) := by
            rw [← hsplit]
            ring
/-- Direct formalization of the canonical-kernel growth in (10.34)--(10.38)
for `κ = b = 1`.  The constant is explicit and depends only on `E`; no kernel
growth or phase expansion is assumed. -/
private theorem canonicalKernelGrowth_one {E : ℝ} (hE : 1 ≤ E) :
    CanonicalKernelGrowth 1 E := by
  let c : ℝ := 4 * (E + 2)
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    linarith
  filter_upwards [eventually_ge_atTop
      (max E (Real.exp 9 + Real.exp 1 + 2))] with s hs
  have hsE : E ≤ s := le_trans (le_max_left _ _) hs
  have hsbig : Real.exp 9 + Real.exp 1 + 2 ≤ s :=
    le_trans (le_max_right _ _) hs
  have hsbase : Real.exp 1 + 2 ≤ s := by
    have he9 : 0 < Real.exp 9 := Real.exp_pos 9
    linarith
  have hspos : 0 < s := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hdenE : 0 < s + E := by linarith
  have hdene : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
  have hcpos : 0 < c := by dsimp [c]; linarith
  let x : ℝ := xi (s - 1)
  let d : ℝ := c / (s + Real.exp 1)
  let A : ℝ := x + d
  have hsxm1 : Real.exp 9 ≤ s - 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hsxm1one : 1 < s - 1 := by
    have he9one : 1 < Real.exp 9 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hx9 : 9 < x := by
    dsimp [x]
    have hlog := log_lt_xi
      ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 9)).trans hsxm1)
    have hlog9 : 9 ≤ Real.log (s - 1) := by
      have hp : 0 < s - 1 := lt_of_lt_of_le (Real.exp_pos 9) hsxm1
      rw [← Real.exp_log hp] at hsxm1
      exact Real.exp_le_exp.mp hsxm1
    linarith
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hApos : 0 < A := by dsimp [A]; linarith
  have hratioLower : (1 / 2 : ℝ) ≤ (s - 1) / (s + Real.exp 1) := by
    apply (le_div_iff₀ hdene).2
    linarith [hsbase]
  have hdsm1 : 2 * (E + 2) ≤ d * (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hratioLower hcpos.le
    have heq : c * ((s - 1) / (s + Real.exp 1)) = d * (s - 1) := by
      dsimp [d]
      field_simp [ne_of_gt hdene]
    rw [heq] at hm
    dsimp [c] at hm
    linarith
  have hratioUpper : (s + E - 1) / (s + Real.exp 1) ≤ 2 := by
    apply (div_le_iff₀ hdene).2
    linarith [hsE, Real.exp_pos 1]
  have hdterm : d * (s + E - 1) ≤ 2 * c := by
    have hm := mul_le_mul_of_nonneg_left hratioUpper hcpos.le
    have heq : c * ((s + E - 1) / (s + Real.exp 1)) = d * (s + E - 1) := by
      dsimp [d]
      field_simp [ne_of_gt hdene]
    rw [heq] at hm
    simpa [mul_comm] using hm
  let q : ℝ := d * (s - 1) - (E + 1)
  have hq : E + 3 ≤ q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hxq : 9 * (E + 3) < x * q := by
    have h1 := mul_lt_mul_of_pos_right hx9 hqpos
    have h2 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 9)
    nlinarith
  have hmain : (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := by
    have hgap : d * (s + E - 1) < x * q := by
      have hcval : 2 * c = 8 * (E + 2) := by dsimp [c]; ring
      rw [hcval] at hdterm
      nlinarith
    dsimp [A, q] at hgap ⊢
    nlinarith
  have hxEq : Real.exp x - 1 = (s - 1) * x := by
    dsimp [x]
    exact xi_equation hsxm1one
  have hexpLower : (1 + d) * Real.exp x ≤ Real.exp A := by
    have h := Real.add_one_le_exp d
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    rw [mul_comm (Real.exp x), ← Real.exp_add] at hm
    simpa [A, add_comm] using hm
  have hnumerator : (s + E) * A < Real.exp A - 1 := by
    calc
      (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := hmain
      _ = (1 + d) * Real.exp x - 1 := by rw [← hxEq]; ring
      _ ≤ Real.exp A - 1 := by linarith
  have hquotient : s + E < (Real.exp A - 1) / A :=
    (lt_div_iff₀ hApos).2 (by simpa [mul_comm] using hnumerator)
  have hphaseInt :
      (Real.exp A - 1) / A ≤
        ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) := by
    rw [← integral_exp_endpoint A s (ne_of_gt hApos)]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    · have hpcont : ContinuousOn (lowerPhase 1 c) (Icc (s - 1) s) :=
        (lowerPhase_continuousOn (show 0 ≤ s - 1 by linarith)).mono
          (by intro t ht; exact ht.1)
      have hpcontU : ContinuousOn (lowerPhase 1 c) (uIcc (s - 1) s) := by
        simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using hpcont
      have hdiff : ContinuousOn
          (fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s) :=
        continuousOn_const.sub hpcontU
      have hccomp : ContinuousOn
          (fun u : ℝ => Real.exp (lowerPhase 1 c s - lowerPhase 1 c u))
          (uIcc (s - 1) s) := by
        change ContinuousOn
          (Real.exp ∘ fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s)
        exact Real.continuous_exp.comp_continuousOn hdiff
      exact hccomp.intervalIntegrable
    · intro t ht
      apply Real.exp_le_exp.mpr
      have hinc := lowerPhase_increment_ge hcpos.le hsbase ht
      simpa [A, x, d, add_mul] using hinc
  have hintgt : s + E <
      ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) :=
    lt_of_lt_of_le hquotient hphaseInt
  refine ⟨hdenE, ?_⟩
  rw [lowerKernel]
  norm_num only [one_div]
  simpa [div_eq_inv_mul] using (one_lt_div hdenE).2 hintgt
end Section10Lemma1022
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
set_option autoImplicit false
set_option maxHeartbeats 800000
open Section10CanonicalXi
/-- Conjugating the local integral inequality (10.33) by the canonical phase
turns the canonical-kernel estimate into the strict local growth used at the
least downward crossing. -/
private lemma weighted_strict_growth
    {b E c s L : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hden : 0 < s + E)
    (hs : 0 ≤ s - 1)
    (hfcont : ContinuousOn f (Icc (s - 1) s))
    (hlocal : (s + E) * f s ≥ b * ∫ t in s - 1..s, f t)
    (hkernel : 1 < lowerKernel b E c s)
    (hfloor : ∀ t ∈ Icc (s - 1) s, L ≤ lowerWeighted f b c t)
    (hL : 0 < L) :
    L < lowerWeighted f b c s := by
  have hphasecont : ContinuousOn (lowerPhase b c) (Icc (s - 1) s) :=
    (lowerPhase_continuousOn hs).mono (by intro t ht; exact ht.1)
  have hintegrableF : IntervalIntegrable f volume (s - 1) s :=
    by
      rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hfcont
      exact hfcont.intervalIntegrable
  have hminor : ∀ t ∈ Icc (s - 1) s,
      L * Real.exp (-lowerPhase b c t) ≤ f t := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_right (hfloor t ht)
      (Real.exp_pos (-lowerPhase b c t)).le
    simpa [lowerWeighted, mul_assoc, ← Real.exp_add] using hmul
  have hminorCont : ContinuousOn
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) (Icc (s - 1) s) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn hphasecont.neg))
  have hminorIntegrable : IntervalIntegrable
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) volume (s - 1) s := by
    rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hminorCont
    exact hminorCont.intervalIntegrable
  have hminorInt := intervalIntegral.integral_mono_on (by linarith)
    hminorIntegrable hintegrableF hminor
  have hdiv : b * (∫ t in s - 1..s, f t) / (s + E) ≤ f s := by
    apply (div_le_iff₀ hden).2
    linarith
  have hweighted : lowerKernel b E c s * L ≤ lowerWeighted f b c s := by
    rw [lowerKernel, lowerWeighted]
    have hexpPos : 0 < Real.exp (lowerPhase b c s) := Real.exp_pos _
    have hfactor :
        (∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)) =
          Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← Real.exp_add]
      ring_nf
    rw [hfactor]
    calc
      (b / (s + E) *
          (Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t))) * L
          = (b * (∫ t in s - 1..s,
              L * Real.exp (-lowerPhase b c t)) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                rw [intervalIntegral.integral_const_mul]
                ring
      _ ≤ (b * (∫ t in s - 1..s, f t) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hminorInt hb.le)
                    hden.le) hexpPos.le
      _ ≤ f s * Real.exp (lowerPhase b c s) :=
        mul_le_mul_of_nonneg_right hdiv hexpPos.le
  nlinarith [mul_lt_mul_of_pos_right hkernel hL]
/-- Source-faithful topological half of Suzuki Lemma 10.22.  The canonical
kernel estimate is obtained from `canonicalKernel_growth`; neither the desired
barrier nor first-crossing exclusion is a premise.  One common eventual
threshold is fixed before the least-crossing argument, so every later point has
both the local inequality and the strict kernel estimate. -/
private theorem lemma10_22_lower_barrier_eventually_of_kernel
    {b E s₀ : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (_hE : 1 ≤ E)
    (hcanonical : CanonicalKernelGrowth b E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in b..s, xi (t / b)) -
        c * Real.log (s + Real.exp 1)) < f s := by
  rcases hcanonical with ⟨c, hc, hk⟩
  have hfuture : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := hlocal.and hk
  rcases (eventually_atTop.1 hfuture) with ⟨S₁, hS₁⟩
  let S : ℝ := max S₁ (max (s₀ + 1) 1)
  have hSfuture : ∀ s, S ≤ s →
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := by
    intro s hs
    exact hS₁ s (le_trans (le_max_left _ _) hs)
  have hSbig : max (s₀ + 1) 1 ≤ S := le_max_right _ _
  have hSm1 : s₀ ≤ S - 1 := by
    linarith [le_trans (le_max_left (s₀ + 1) 1) hSbig]
  let g : ℝ → ℝ := lowerWeighted f b c
  have hgcont : ContinuousOn g (Ici (S - 1)) := by
    exact (lowerWeighted_continuousOn hs₀ hcont).mono
      (by intro t ht; exact hSm1.trans ht)
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : S - 1 ≤ S))
    (hgcont.mono (by intro t ht; exact ht.1))
  let L : ℝ := g u
  have hLpos : 0 < L := by
    dsimp only [L, g, lowerWeighted]
    exact mul_pos (hpos u (hSm1.trans hu.1)) (Real.exp_pos _)
  have hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t := by
    intro t ht
    exact humin ht
  have hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s := by
    intro s hs hfloor
    have hsdata := hSfuture s hs
    have hs₀' : s₀ ≤ s - 1 := by linarith
    have hsnonneg : 0 ≤ s - 1 := hs₀.trans hs₀'
    exact weighted_strict_growth hb hsdata.2.1 hsnonneg
      (hcont.mono (by intro t ht; exact hs₀'.trans ht.1)) hsdata.1 hsdata.2.2
      hfloor hLpos
  have htail : ∀ s, S ≤ s → L < g s :=
    least_downward_crossing hgcont hinit hboost
  let d : ℝ := max 0 (-Real.log L / Real.log (S + Real.exp 1))
  refine ⟨c + d, by dsimp [d]; linarith [le_max_left 0 (-Real.log L / Real.log (S + Real.exp 1))], ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have hlogpos : 0 < Real.log (s + Real.exp 1) := Real.log_pos (by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
  have hdnonneg : 0 ≤ d := le_max_left _ _
  have hbar := htail s hs
  dsimp only [g, lowerWeighted, lowerPhase] at hbar
  have hLlog : -d * Real.log (s + Real.exp 1) ≤ Real.log L := by
    have hSlog : 0 < Real.log (S + Real.exp 1) := Real.log_pos (by
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
    have hlogs : Real.log (S + Real.exp 1) ≤ Real.log (s + Real.exp 1) :=
      Real.strictMonoOn_log.monotoneOn
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < S + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < s + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by linarith)
    dsimp only [d]
    have hd : -Real.log L / Real.log (S + Real.exp 1) ≤ d := le_max_right _ _
    have hd' : -Real.log L ≤ d * Real.log (S + Real.exp 1) :=
      (div_le_iff₀ hSlog).mp hd
    have hmul := mul_le_mul_of_nonneg_left hlogs hdnonneg
    linarith
  have hrewrite :
      Real.exp (-(∫ t in b..s, xi (t / b)) - (c + d) * Real.log (s + Real.exp 1)) ≤
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) := by
    rw [← Real.exp_log hLpos]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hfromWeighted :
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) < f s := by
    have hepos := Real.exp_pos ((∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1))
    have hmul :
        (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
          c * Real.log (s + Real.exp 1))) *
            Real.exp ((∫ t in b..s, xi (t / b)) +
              c * Real.log (s + Real.exp 1)) <
          f s * Real.exp ((∫ t in b..s, xi (t / b)) +
            c * Real.log (s + Real.exp 1)) := by
      have hcancel :
          (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1))) *
              Real.exp ((∫ t in b..s, xi (t / b)) +
                c * Real.log (s + Real.exp 1)) = L := by
        let phase : ℝ := (∫ t in b..s, xi (t / b)) +
          c * Real.log (s + Real.exp 1)
        have hneg : -(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1) = -phase := by
          dsimp [phase]
          ring
        rw [hneg]
        change (L * Real.exp (-phase)) * Real.exp phase = L
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hcancel]
      exact hbar
    exact lt_of_mul_lt_mul_right hmul hepos.le
  exact lt_of_le_of_lt hrewrite hfromWeighted
/-- Suzuki Lemma 10.22 specialized to the κ=b=1 application used in Section 13. -/
private theorem lemma10_22_lower_barrier_one
    {E s₀ : ℝ} {f : ℝ → ℝ}
    (hE : 1 ≤ E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in (1 : ℝ)..s, xi t) -
        c * Real.log (s + Real.exp 1)) < f s := by
  simpa using lemma10_22_lower_barrier_eventually_of_kernel
    (b := (1 : ℝ)) (E := E) (s₀ := s₀) (f := f)
    (by norm_num) hE (canonicalKernelGrowth_one hE) hs₀ hcont hpos (by simpa using hlocal)
end Section10Lemma1022
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The dimension-one local-product contract gives the needed lower edge for
Claim 14.5's finite Euler product. -/
private theorem claim14_5VProduct_lower_of_localProduct
    {S : BoundingSieve} {D K : ℝ} (hD : 2 ≤ D)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    1 ≤ claim14_5VProduct S D *
      ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := by
  have hraw := hlocal 2 D (by norm_num) hD
  have hsets :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < D) =
        S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < D) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, _hp2, hpD⟩
      exact ⟨hp, hpD⟩
    · rintro ⟨hp, hpD⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨hp, by exact_mod_cast hpprime.two_le, hpD⟩
  have hrewrite : suzukiLocalRatio S 2 D =
      (claim14_5VProduct S D)⁻¹ := by
    unfold suzukiLocalRatio claim14_5VProduct
    rw [hsets, Finset.prod_inv_distrib]
  have hraw' : (claim14_5VProduct S D)⁻¹ ≤
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) := by
    rw [← hrewrite]
    exact hlocal 2 D (by norm_num) hD
  have hVpos : 0 < claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_pos
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
  have hmul := mul_le_mul_of_nonneg_left hraw' hVpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hVpos)] at hmul
  simpa [mul_assoc] using hmul
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000
/-- On the window `[s-1,s]`, the explicit positive adjoint has weight at least
its current weight.  This is the order input that turns pairing-zero into the
local premise of Suzuki's Lemma 10.22. -/
private lemma section13AdjointPlus_window_lower
    {s t : ℝ} (hs : 4 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    section13AdjointPlus s ≤ section13AdjointPlus (t + 1) := by
  dsimp [section13AdjointPlus]
  have hprod : 0 ≤ (t - (s - 1)) * (t + (s - 1)) :=
    mul_nonneg (by linarith [ht.1]) (by linarith [ht.1, hs])
  nlinarith
/-- The Lemma-10.22 local lower inequality is a theorem of `Qhat`, not an
extra premise.  Pairing-zero says that the adjoint-weighted window integral is
`s q(s) Qhat(s)`; positivity of `Qhat` and monotonicity of the explicit
quadratic adjoint remove the weight. -/
private theorem section13Qhat_lemma1022_local_premise
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        ∫ t in s - 1..s, section13Qhat H t := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
  have hab : s - 1 ≤ s := by linarith
  have hqpos : 0 < section13AdjointPlus s := by
    dsimp [section13AdjointPlus]
    nlinarith [sq_nonneg (s - 1)]
  have hQcont : ContinuousOn (section13Qhat H) (Icc (s - 1) s) :=
    (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
      intro t ht
      exact (by linarith [ht.1] : 0 < t))
  have hleftInt : IntervalIntegrable
      (fun t => section13AdjointPlus s * section13Qhat H t) volume (s - 1) s :=
    by
      have hc : ContinuousOn
          (fun t : ℝ => section13AdjointPlus s * section13Qhat H t)
          (Icc (s - 1) s) :=
        (continuousOn_const : ContinuousOn
          (fun _t : ℝ => section13AdjointPlus s) (Icc (s - 1) s)).mul hQcont
      rw [← uIcc_of_le hab] at hc
      exact hc.intervalIntegrable
  have hrightInt : IntervalIntegrable
      (fun t => section13AdjointPlus (t + 1) * section13Qhat H t) volume (s - 1) s := by
    have hqcont : ContinuousOn (fun t : ℝ => section13AdjointPlus (t + 1))
        (Icc (s - 1) s) :=
      ((continuous_id.add continuous_const).pow 2 |>.sub
        (continuous_const.mul (continuous_id.add continuous_const)) |>.add
        continuous_const).continuousOn
    have hc := hqcont.mul hQcont
    rw [← uIcc_of_le hab] at hc
    exact hc.intervalIntegrable
  have hweighted :
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
        ∫ t in s - 1..s,
          section13AdjointPlus (t + 1) * section13Qhat H t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hleftInt hrightInt
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (section13AdjointPlus_window_lower hs ht)
      (section13Qhat_pos hH.toSection13HatContract (by linarith [ht.1])).le
  have hpair := section13Qhat_pairing_zero hH (by linarith : 3 < s)
  simp only [section10SignedPairing, one_mul, sub_eq_zero] at hpair
  have hsQ :
      (∫ t in s - 1..s, section13Qhat H t) ≤ s * section13Qhat H s := by
    apply (mul_le_mul_iff_of_pos_left hqpos).mp
    calc
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
          ∫ t in s - 1..s,
            section13AdjointPlus (t + 1) * section13Qhat H t := hweighted
      _ = section13AdjointPlus s * (s * section13Qhat H s) := by
        rw [← hpair]
        ring
  have hQpos := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
  nlinarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1600000
private lemma proposition1023_coarse_phase_exported :
    ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) +
          proposition131iiPhaseConstant * s := by
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with s hs
  have hs1 : 1 ≤ s := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hxiInt : IntervalIntegrable Section10CanonicalXi.xi volume (1 : ℝ) s :=
    Section10CanonicalXi.xi_continuous.intervalIntegrable 1 s
  let M := Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant
  have hMInt : IntervalIntegrable (fun _ : ℝ => M) volume 1 s :=
    continuous_const.intervalIntegrable 1 s
  have hmono : (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
      ∫ _t in (1 : ℝ)..s, M := by
    apply intervalIntegral.integral_mono_on hs1 hxiInt hMInt
    intro t ht
    have h := Section10CanonicalXi.coarse_phase_uniform_on_Icc hs ht
    change Section10CanonicalXi.xi t ≤
      Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant at h
    exact h
  rw [intervalIntegral.integral_const] at hmono
  change (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M at hmono
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
    apply Real.log_nonneg
    have hlogs2 : 2 ≤ Real.log s := by
      rw [← Real.exp_log hspos] at hs
      exact Real.exp_le_exp.mp hs
    have hm := Real.strictMonoOn_log.monotoneOn hspos
      (mul_pos (by norm_num) hspos) (by nlinarith : s ≤ 3 * s)
    linarith
  have hA0 : 0 ≤ proposition131iiPhaseConstant := by
    unfold proposition131iiPhaseConstant
    have hx := Section10CanonicalXi.xi_pos
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2))
    have hl : 0 ≤ Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3) :=
      Real.log_nonneg (by linarith)
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M := hmono
    _ ≤ s * M := by nlinarith
    _ = s * Real.log s + s * Real.log (Real.log (3 * s)) +
        proposition131iiPhaseConstant * s := by dsimp [M]; ring
/-- Proposition 13.1(ii), lower half, uniformly for the two signs.  All analytic
inputs are extracted from the Section-13 source contract. -/
private theorem proposition131iiUniformQuantitativeLower_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Proposition131iiUniformQuantitativeLower H := by
  have hlocal := section13Qhat_lemma1022_local_premise hH
  have hlocal' : ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        1 * ∫ t in s - 1..s, section13Qhat H t := by
    simpa only [one_mul] using hlocal
  obtain ⟨c, hc, hbarrier⟩ :=
    Section10Lemma1022.lemma10_22_lower_barrier_one
      (E := (1 : ℝ)) (s₀ := (1 : ℝ))
      (f := section13Qhat H) (by norm_num) (by norm_num)
      (section13Qhat_continuousOn hH.toSection13HatContract |>.mono (by
        intro s hs
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (fun s hs => section13Qhat_pos hH.toSection13HatContract
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (by simpa only [one_mul] using hlocal')
  let A : ℝ := proposition131iiPhaseConstant
  have hphase : ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) + A * s := by
    simpa [A] using proposition1023_coarse_phase_exported
  obtain ⟨η, hη, hη1, hcomparison⟩ :=
    BridgeAssembly.section13_global_uniform_eta hH
  let a : ℝ := (1 - η) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let C : ℝ := max 0 A + c * (1 + Real.exp 1) + |Real.log a|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have htail : ∀ᶠ s : ℝ in atTop,
      ∀ sign : ErrorSign, proposition131iiLowerProfile C s ≤ H.T sign s := by
    filter_upwards [hbarrier, hphase, eventually_ge_atTop (3 : ℝ)] with s hbar hph hs
    have hspos : 0 < s := by linarith
    have harg : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
    have hlogarg : Real.log (s + Real.exp 1) ≤ s + Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos harg
      linarith
    have hc0 : 0 ≤ c := le_trans (by norm_num) hc
    have hclog : c * Real.log (s + Real.exp 1) ≤ c * (1 + Real.exp 1) * s := by
      have hmul := mul_le_mul_of_nonneg_left hlogarg hc0
      have hce : c * Real.exp 1 ≤ c * Real.exp 1 * s := by
        nlinarith [mul_nonneg hc0 (Real.exp_pos 1).le]
      nlinarith
    have hA : A ≤ max 0 A := le_max_right 0 A
    have hmaxA0 : 0 ≤ max 0 A := le_max_left 0 A
    have habs0 : 0 ≤ |Real.log a| := abs_nonneg _
    have hlogA : -Real.log a ≤ |Real.log a| := neg_le_abs _
    have hlogScaled : -Real.log a ≤ |Real.log a| * s := by
      calc
        -Real.log a ≤ |Real.log a| := hlogA
        _ ≤ |Real.log a| * s := by nlinarith
    have hexponent :
        -s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s ≤
          Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1)) := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right hA hspos.le]
    have hbar' :
        Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
          c * Real.log (s + Real.exp 1)) < section13Qhat H s := by
      simpa using hbar
    have hprofileQ : proposition131iiLowerProfile C s <
        a * section13Qhat H s := by
      have hexp := Real.exp_le_exp.mpr hexponent
      have halog : Real.exp (Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1))) =
          a * Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
              c * Real.log (s + Real.exp 1)) := by
        rw [Real.exp_sub, Real.exp_log ha]
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        ring
      unfold proposition131iiLowerProfile
      rw [halog] at hexp
      exact hexp.trans_lt (mul_lt_mul_of_pos_left hbar' ha)
    intro sign
    have hcmp := section13_comparison_of_P_abs_le hη.le hη1 (hcomparison s hs)
    cases sign with
    | plus =>
        exact hprofileQ.le.trans hcmp.1
    | minus =>
        exact hprofileQ.le.trans hcmp.2.2.1
  rcases eventually_atTop.1 htail with ⟨M₀, hM₀⟩
  let M : ℝ := max 3 M₀
  refine ⟨C, M, hC, le_max_left _ _, ?_⟩
  intro sign s hs
  exact hM₀ s (le_trans (le_max_right 3 M₀) hs) sign
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
open Asymptotics
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The moving source cutoff is positive already for every natural `q ≥ 2`;
no eventual threshold is needed in the finite quotient branch. -/
private theorem sourceSigma_pos_of_nat_two_le
    {q : ℕ} {d : ℝ} (hq : 2 ≤ q) :
    0 < sourceSigma (q : ℝ) d := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have harg : 0 < 27 * (q : ℝ) := by positivity
  have hexp : Real.exp 1 < 27 * (q : ℝ) := by
    refine Real.exp_one_lt_d9.trans ?_
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have honeLog : 1 < Real.log (27 * (q : ℝ)) :=
    (Real.lt_log_iff_exp_lt harg).2 hexp
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos hlogq _) (Real.log_pos honeLog)
/-- The logarithmic side condition used below is not valid for every `K > 1`,
but it is uniform on the source high-coordinate region once `K` crosses a fixed
threshold.  This isolates exactly the small-`K` split hidden by `≪`: `log K` is
positive for `K > 1`, and `log log K = o(log K)` gives, eventually,
`log K ≤ 4 log s` for every `s ≥ √K / log K`. -/
private theorem claim145_caseA_highS_log_relation_eventually :
    ∀ᶠ K : ℝ in atTop, 1 < K ∧ ∀ s : ℝ,
      Real.sqrt K / Real.log K ≤ s → Real.log K ≤ 4 * Real.log s := by
  have hlo := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hcomp : ∀ᶠ K : ℝ in atTop,
      |Real.log (Real.log K)| ≤ (1 / 4 : ℝ) * |Real.log K| :=
    Real.tendsto_log_atTop.eventually hlo
  filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hcomp] with K hK hlogK1 hll
  refine ⟨hK, ?_⟩
  intro s hs
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := (div_pos hsqrt hlogK).trans_le hs
  have hsqrtle : Real.sqrt K ≤ s * Real.log K :=
    (div_le_iff₀ hlogK).mp hs
  have hlogineq := Real.log_le_log hsqrt hsqrtle
  rw [Real.log_sqrt (by linarith),
    Real.log_mul (ne_of_gt hs0) (ne_of_gt hlogK)] at hlogineq
  rw [abs_of_nonneg (Real.log_nonneg hlogK1),
    abs_of_nonneg hlogK.le] at hll
  nlinarith
/-- The first `≪` in Suzuki Claim 14.5, Case A, high-`s` branch, with
the implicit constant made explicit.  Positivity of `log K` is exactly `1 < K`;
`log K ≤ 4 log s` is the large-`K` threshold consequence used to square
`s ≥ √K / log K`.  The result is the literal
`log D ≪ K^Θ ≪ s^(2Θ) (log s)^(2Θ)` chain. -/
private theorem claim145_caseA_highS_power_chain
    {D K s C1 Θ : ℝ}
    (hK : 1 < K) (hs : Real.sqrt K / Real.log K ≤ s)
    (hlogs : Real.log K ≤ 4 * Real.log s)
    (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ) := by
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := (div_pos hsqrt hlogK).trans_le hs
  have hlogs0 : 0 < Real.log s := by nlinarith [hlogs]
  have hsqrt_le : Real.sqrt K ≤ s * Real.log K := by
    exact (div_le_iff₀ hlogK).mp hs
  have hsqrt_le' : Real.sqrt K ≤ 4 * s * Real.log s := by
    calc
      Real.sqrt K ≤ s * Real.log K := hsqrt_le
      _ ≤ s * (4 * Real.log s) := mul_le_mul_of_nonneg_left hlogs hs0.le
      _ = 4 * s * Real.log s := by ring
  have hKnonneg : 0 ≤ K := by linarith
  have hKbound : K ≤ 16 * s ^ 2 * (Real.log s) ^ 2 := by
    have hrhs0 : 0 ≤ 4 * s * Real.log s := by positivity
    have hsquare : (Real.sqrt K) ^ 2 ≤ (4 * s * Real.log s) ^ 2 :=
      (sq_le_sq₀ hsqrt.le hrhs0).2 hsqrt_le'
    rw [Real.sq_sqrt hKnonneg] at hsquare
    nlinarith
  have hrpow := Real.rpow_le_rpow hKnonneg hKbound hΘ
  have hfactor : (16 * s ^ 2 * (Real.log s) ^ 2) ^ Θ =
      (16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 16 * s ^ 2) (sq_nonneg _),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg s)]
    have hs2 : s ^ (2 : ℕ) = s ^ (2 : ℝ) := by norm_num [Real.rpow_two]
    have hls2 : (Real.log s) ^ (2 : ℕ) = (Real.log s) ^ (2 : ℝ) := by
      norm_num [Real.rpow_two]
    rw [hs2, hls2, ← Real.rpow_mul hs0.le, ← Real.rpow_mul hlogs0.le]
  rw [hfactor] at hrpow
  calc
    Real.log D ≤ C1 * K ^ Θ := hsmall
    _ ≤ C1 * ((16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ)) :=
      mul_le_mul_of_nonneg_left hrpow hC1
    _ = _ := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
private theorem claim145_caseA_highS_sourceL_le_logK
    {D K C1 Θ : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (_hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    suzukiSourceL D K ≤
      (Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|) * Real.log K := by
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    nlinarith [sq_nonneg (K - 3)]
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
  have hloglog2 : -Real.log (Real.log 2) ≤
      |Real.log (Real.log 2)| * Real.log K :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
  unfold suzukiSourceL
  rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
  nlinarith
private theorem claim145_caseA_highS_sourceSigma_le_Kbound
    {D K C1 Θ d : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (_hΘ : 0 ≤ Θ) (hd : 0 < d)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    sourceSigma D d ≤
      (C1 ^ (1 / d)) *
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log (Real.log 27 / Real.log 2 + 1)|)
        * K ^ (Θ / d) * Real.log K := by
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hC1pow : 0 < C1 ^ (1 / d) := Real.rpow_pos_of_pos hC1 _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by
    dsimp [R]
    positivity
  have hpow : (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := by
    exact Real.rpow_le_rpow hlogD.le hsmall (by positivity : 0 ≤ 1 / d)
  have hpow' : (Real.log D) ^ (1 / d) ≤ C1 ^ (1 / d) * K ^ (Θ / d) := by
    calc
      (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := hpow
      _ = C1 ^ (1 / d) * K ^ (Θ / d) := by
        rw [Real.mul_rpow hC1.le (Real.rpow_nonneg hK0.le _),
          ← Real.rpow_mul hK0.le]
        congr 2
        exact mul_one_div Θ d
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    nlinarith [Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hll : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogterm :
      Real.log (Real.log (27 * D)) ≤
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K := by
    have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
    have hlogR : Real.log R ≤ |Real.log R| * Real.log K :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
    have hbonus : 0 ≤ |Real.log (Real.log 2)| * Real.log K := by positivity
    nlinarith [hll, hloglogD]
  unfold sourceSigma
  calc
    (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) ≤
        (C1 ^ (1 / d) * K ^ (Θ / d)) *
          ((Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K) := by
      exact mul_le_mul hpow' hlogterm (Real.log_pos hlog27D_one).le
        (mul_nonneg hC1pow.le (Real.rpow_nonneg hK0.le _))
    _ = _ := by
      dsimp [R]
      ring
private theorem claim145_caseA_highS_log_gain_of_growth_with_constant
    {D K s d C1 Θ A : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 1 < s)
    (_hC1 : 0 < C1)
    (hchain : Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) *
      (Real.log s) ^ (2 * Θ))
    (hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ)) :
    s * (Real.log (Real.log (3 * K)) +
        2 * Real.log (Real.log (3 * s)) + A) ≤
      s * Real.log (1 + s ^ d / Real.log D) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogK3 : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlogs3 : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos hs
  let B : ℝ := Real.exp A * (Real.log (3 * K) * (Real.log (3 * s)) ^ 2)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hdenBound : Real.log D * B ≤ s ^ d := by
    have hchain' := mul_le_mul_of_nonneg_right hchain hB.le
    have hpowid : s ^ d = s ^ (d - 2 * Θ) * s ^ (2 * Θ) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    rw [hpowid]
    dsimp [B] at hchain' ⊢
    have hsPow : 0 ≤ s ^ (2 * Θ) := Real.rpow_nonneg hs0.le _
    calc
      Real.log D *
          (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) ≤
          (C1 * 16 ^ Θ * s ^ (2 * Θ) * Real.log s ^ (2 * Θ)) *
            (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) := hchain'
      _ = ((Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
            (Real.log (3 * K) * Real.log (3 * s) ^ 2)) * s ^ (2 * Θ) := by ring
      _ ≤ s ^ (d - 2 * Θ) * s ^ (2 * Θ) :=
        mul_le_mul_of_nonneg_right hgrowth hsPow
  have hratio : B ≤ s ^ d / Real.log D := by
    exact (le_div_iff₀ hlogD).2 (by simpa [mul_comm] using hdenBound)
  have hBone : B ≤ 1 + s ^ d / Real.log D :=
    hratio.trans (le_add_of_nonneg_left (by norm_num))
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have hlog := Real.log_le_log hB hBone
  have hlogB : Real.log B = A + Real.log (Real.log (3 * K)) +
      2 * Real.log (Real.log (3 * s)) := by
    dsimp [B]
    rw [Real.log_mul (Real.exp_ne_zero A)
      (ne_of_gt (mul_pos hlogK3 (sq_pos_of_pos hlogs3))),
      Real.log_exp, Real.log_mul (ne_of_gt hlogK3)
        (ne_of_gt (sq_pos_of_pos hlogs3)), Real.log_pow]
    ring
  rw [hlogB] at hlog
  apply mul_le_mul_of_nonneg_left _ hs0.le
  linarith
private theorem claim145_caseA_highS_log_gain_with_constant_eventually
    {d C1 Θ A : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log K ≤ 4 * Real.log s →
      Real.log D ≤ C1 * K ^ Θ →
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + A) ≤
        s * Real.log (1 + s ^ d / Real.log D) := by
  let B : ℝ := 32 * Real.exp A * C1 * (16 : ℝ) ^ Θ
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hS : ∀ᶠ t : ℝ in atTop,
      B * (Real.log t) ^ (2 * Θ + 3) ≤ t ^ (d - 2 * Θ) :=
    MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow B (2 * Θ + 3) hgap
  rcases eventually_atTop.1 hS with ⟨S0, hS0⟩
  have hsqrtS : ∀ᶠ K : ℝ in atTop, S0 ≤ Real.sqrt K / Real.log K := by
    filter_upwards [MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow S0 1
      (by norm_num : (0 : ℝ) < 1 / 2),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with K hlarge hlogK
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hlarge
    exact (le_div_iff₀ hlogK).2 hlarge
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      claim145_caseA_highS_log_relation_eventually, hsqrtS]
      with K hK3 hlogK1 hrel hsqrtSK
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hlogrel hsmall
  have hD1 : 1 < D := by linarith
  have hs1 : 1 < s := by linarith
  have hlog3s : Real.log (3 * s) ≤ 2 * Real.log s := by
    have hs0 : 0 < s := by linarith
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hs0)]
    have hlog3le : Real.log 3 ≤ Real.log s :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hs0 (by linarith : (3 : ℝ) ≤ s)
    linarith
  have hlog3s0 : 0 ≤ Real.log (3 * s) := (Real.log_pos (by nlinarith)).le
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (ne_of_gt (by linarith : 0 < K))]
    have hlog3le : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) (by linarith : 0 < K)
        (by linarith : (3 : ℝ) ≤ K)
    linarith
  have hBbound :
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤ 32 * (Real.log s) ^ 3 := by
    have hsq : (Real.log (3 * s)) ^ 2 ≤ 4 * (Real.log s) ^ 2 := by
      have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
      have hh := (sq_le_sq₀ hlog3s0 (by positivity : 0 ≤ 2 * Real.log s)).2 hlog3s
      nlinarith
    calc
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤
          (2 * Real.log K) * (4 * (Real.log s) ^ 2) := by
        gcongr
      _ ≤ (8 * Real.log s) * (4 * (Real.log s) ^ 2) := by
        have hsq0 : 0 ≤ 4 * (Real.log s) ^ 2 := by positivity
        nlinarith
      _ = 32 * (Real.log s) ^ 3 := by ring
  have hchain := claim145_caseA_highS_power_chain hK1 hsqrt hlogrel hC1.le hΘ hsmall
  have hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ) := by
    have hfront : 0 ≤ Real.exp A * C1 * (16 : ℝ) ^ Θ * (Real.log s) ^ (2 * Θ) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos A).le hC1.le)
        (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsGrow :
        B * (Real.log s) ^ (2 * Θ + 3) ≤ s ^ (d - 2 * Θ) :=
      hS0 s (hsqrtSK.trans hsqrt)
    have hpowSplit :
        (Real.log s) ^ (2 * Θ) * (32 * (Real.log s) ^ 3) =
          32 * (Real.log s) ^ (2 * Θ + 3) := by
      calc
        _ = 32 * ((Real.log s) ^ (2 * Θ) * (Real.log s) ^ 3) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (Real.log s) 3,
            ← Real.rpow_add (Real.log_pos (by linarith : 1 < s))]
          norm_num
    calc
      (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (Real.log (3 * K) * Real.log (3 * s) ^ 2) ≤
        (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (32 * (Real.log s) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hBbound hfront
      _ = B * (Real.log s) ^ (2 * Θ + 3) := by
        dsimp [B]
        calc
          _ = (Real.exp A * C1 * 16 ^ Θ) *
              (Real.log s ^ (2 * Θ) * (32 * Real.log s ^ 3)) := by ring
          _ = _ := by rw [hpowSplit]; ring
      _ ≤ s ^ (d - 2 * Θ) := hsGrow
  exact claim145_caseA_highS_log_gain_of_growth_with_constant
    hD1 hK1 hs1 hC1 hchain hgrowth
private theorem claim145_caseA_highS_exp_le_profile
    {D K s d C : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 4 ≤ s)
    (hL1 : 1 ≤ suzukiSourceL D K)
    (hsourceLarge : Real.exp 1 * suzukiSourceL D K ≤ s - 2)
    (hLprod : suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s))
    (hgain :
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + (C + 3 + Real.log 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D)) :
    Real.exp
        (suzukiSourceL D K +
          (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
      (1 + s ^ d / Real.log D) ^ s * proposition131iiLowerProfile C s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hLs : suzukiSourceL D K ≤ s := by
    have hE : 1 ≤ Real.exp 1 := (Real.one_le_exp zero_le_one)
    have hL0 : 0 ≤ suzukiSourceL D K := by linarith
    have hmul : suzukiSourceL D K ≤ Real.exp 1 * suzukiSourceL D K := by
      nlinarith [mul_le_mul_of_nonneg_right hE hL0]
    linarith
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    have hsHalf : s / 2 ≤ s - 2 := by linarith
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hlogL0 : 0 ≤ Real.log (suzukiSourceL D K) := Real.log_nonneg hL1
  have hlog3K : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlog3s : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlogL :
      Real.log (suzukiSourceL D K) ≤
        Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hL1) hLprod
    rw [Real.log_mul (ne_of_gt hlog3K) (ne_of_gt hlog3s)] at h
    exact h
  have htwoLogs : 2 * Real.log s ≤ s := by
    have hsdiv : 0 < s / 2 := by positivity
    have hlogdiv := Real.log_le_sub_one_of_pos hsdiv
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    have hlogeq : Real.log s = Real.log 2 + Real.log (s / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : s / 2 ≠ 0)]
      congr 1
      ring
    rw [hlogeq]
    nlinarith
  have hExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * (Real.log (Real.log (3 * K)) +
          Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
          s * Real.log s := by
    have hstep :
        suzukiSourceL D K +
            (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
          suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) := by
      have h1 : (s - 2) * Real.log (suzukiSourceL D K) ≤ s * Real.log (suzukiSourceL D K) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hlogL0
      have h2 : -(s - 2) * Real.log (s - 2) ≤ -(s - 2) * (Real.log s - Real.log 2) := by
        nlinarith
      nlinarith
    have hstep' :
        suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) ≤
          s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s -
            s * Real.log s := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith [hLs, htwoLogs]
    have hstep'' :
        s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s - s * Real.log s ≤
          s * (Real.log (Real.log (3 * K)) +
            Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
            s * Real.log s := by
      have hm := mul_le_mul_of_nonneg_left hlogL hs0.le
      nlinarith
    exact hstep.trans <| hstep'.trans hstep''
  have hfinalExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D) -
          s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s := by
    have := hgain
    nlinarith [hExp]
  apply Real.exp_le_exp.mpr at hfinalExp
  unfold proposition131iiLowerProfile
  calc
    _ ≤ Real.exp (s * Real.log (1 + s ^ d / Real.log D) -
        s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) := hfinalExp
    _ = _ := by
      have hlogD : 0 < Real.log D := Real.log_pos hD
      have hbase : 0 < 1 + s ^ d / Real.log D := by
        have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs0.le _
        positivity
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
      congr 1
      ring
private theorem claim145_caseA_highS_front_factor_eventually_uniform_in_S
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
        s * (Real.log D) ^ (-Δ) := by
  have hd0 : 0 < d := by linarith
  let Aσ : ℝ :=
    (C1 ^ (1 / d)) *
      (Θ + |Real.log C1| + |Real.log (Real.log 2)| +
        |Real.log (Real.log 27 / Real.log 2 + 1)|)
  have hAσ : 0 ≤ Aσ := by dsimp [Aσ]; positivity
  have hpowGap : 0 < (d - 2 * Θ) / (2 * d) := by positivity
  have hdom : ∀ᶠ K : ℝ in atTop,
      Aσ * (Real.log K) ^ 2 ≤ K ^ ((d - 2 * Θ) / (2 * d)) := by
    simpa only [Real.rpow_two] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow Aσ 2 hpowGap
  let Q : ℝ := 3 * |Real.log C1| + |Real.log (Real.log 2)| + 3 * Θ + 2
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hprefLog0 : ∀ᶠ K : ℝ in atTop, 4 * Q * Real.log K ≤ Real.sqrt K := by
    simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow (4 * Q) 1
        (by norm_num : (0 : ℝ) < 1 / 2)
  have hpref0 : ∀ᶠ K : ℝ in atTop, ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Q), hprefLog0]
      with K hK3 hlogK1 hsqrtQ hsmallLog
    have hK0 : 0 < K := by linarith
    have hK1 : 1 < K := by linarith
    have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
    have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    have hQlog : Q * Real.log K ≤ Real.sqrt K / 4 := by linarith
    have hQ : Q ≤ Real.sqrt K / 4 := by nlinarith
    intro D hD hsmall
    have hD1 : 1 < D := by linarith
    have hlogD : 0 < Real.log D := Real.log_pos hD1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
    have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
      have hh := Real.log_le_log hlogD hsmall
      rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
      exact hh
    have hcap : Real.log (Real.log D) ≤ (|Real.log C1| + Θ) * Real.log K := by
      have hc := (le_abs_self (Real.log C1)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
      nlinarith only [hloglogD, hc]
    have hpaid : (1 + Δ) * Real.log (Real.log D) ≤
        2 * ((|Real.log C1| + Θ) * Real.log K) :=
      (mul_le_mul_of_nonneg_left hcap (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 1 + Δ ≤ 2) (by positivity))
    have hL := claim145_caseA_highS_sourceL_le_logK hD hK3 hlogK1 hC1 hΘ hsmall
    let P := (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ)
    have hPpos : 0 < P := by dsimp [P]; positivity
    have hlogP : Real.log P ≤ Q * (Real.log K + 1) := by
      have hid : Real.log P = suzukiSourceL D K +
          (1 + Δ) * Real.log (Real.log D) := by
        dsimp [P, suzukiSourceL]
        rw [Real.log_mul (by positivity : Real.log D / Real.log 2 *
            (1 + K / Real.log 2) ≠ 0) (by positivity : Real.log D ^ (1 + Δ) ≠ 0),
          Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
            (by positivity : 1 + K / Real.log 2 ≠ 0), Real.log_rpow hlogD]
      rw [hid]
      dsimp [Q] at hQ0 ⊢
      nlinarith only [hL, hpaid, hQ0]
    calc
      P = Real.exp (Real.log P) := (Real.exp_log hPpos).symm
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        exact hlogP.trans (by nlinarith [hQlog, hQ])
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hdom, hpref0]
      with K hK3 hlogK1 hdomK hpref0K
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall
  have hσbound :=
    claim145_caseA_highS_sourceSigma_le_Kbound (D := D) (K := K) (C1 := C1)
      (Θ := Θ) (d := d) hD hK3 hlogK1 hC1 hΘ hd0 hsmall
  have hsigmaMain : sourceSigma D d ≤ Real.sqrt K / Real.log K := by
    calc
      sourceSigma D d ≤ Aσ * K ^ (Θ / d) * Real.log K := by
        simpa [Aσ] using hσbound
      _ ≤ K ^ ((d - 2 * Θ) / (2 * d)) *
          (K ^ (Θ / d) / Real.log K) := by
        have hscale : 0 ≤ K ^ (Θ / d) / Real.log K := by positivity
        have hh := mul_le_mul_of_nonneg_right hdomK hscale
        rw [show Aσ * K ^ (Θ / d) * Real.log K =
          (Aσ * Real.log K ^ 2) * (K ^ (Θ / d) / Real.log K) by
            field_simp [hlogK.ne']]
        exact hh
      _ = Real.sqrt K / Real.log K := by
        have hsum : (d - 2 * Θ) / (2 * d) + Θ / d = (1 / 2 : ℝ) := by
          field_simp [hd0.ne']
          ring
        rw [show K ^ ((d - 2 * Θ) / (2 * d)) *
            (K ^ (Θ / d) / Real.log K) =
            (K ^ ((d - 2 * Θ) / (2 * d)) * K ^ (Θ / d)) / Real.log K by ring,
          ← Real.rpow_add (by linarith : 0 < K), hsum, Real.sqrt_eq_rpow]
  have hsigmaLe : sourceSigma D d ≤ s := hsigmaMain.trans hsqrt
  have hprefBase :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) :=
    hpref0K D hD hsmall
  have hlocalFactor :=
    claim14_5VProduct_lower_of_localProduct (S := S) (D := D) (K := K) hD hlocal
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hσpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    have hinner : 1 < Real.log (27 * D) := by
      rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
      nlinarith [Real.exp_one_lt_three]
    exact mul_pos (Real.rpow_pos_of_pos hlogD _) (Real.log_pos hinner)
  have haux :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d ≤
        s * Real.exp (Real.sqrt K) := by
    calc
      _ ≤ Real.exp (Real.sqrt K / 2) * s := by gcongr
      _ ≤ s * Real.exp (Real.sqrt K) := by
        have he : Real.exp (Real.sqrt K / 2) ≤ Real.exp (Real.sqrt K) := by
          exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg K])
        nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ s)]
  let R := (Real.log D / Real.log 2) * (1 + K / Real.log 2)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hdenpos : 0 < R * (Real.log D) ^ (1 + Δ) * sourceSigma D d := by
    positivity
  have hdiv : 1 ≤ (s * Real.exp (Real.sqrt K)) /
      (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d) :=
    (le_div_iff₀ hdenpos).2 (by simpa [R] using haux)
  have hscaleR : R ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by
    have hh := mul_le_mul_of_nonneg_left hdiv hRpos.le
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * ((s * Real.exp (Real.sqrt K)) /
          (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d)) := hh
      _ = _ := by
        dsimp [R]
        rw [Real.rpow_neg hlogD.le, Real.rpow_add hlogD, Real.rpow_one]
        field_simp [hlogD.ne', hσpos.ne',
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hscale0 : 0 ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by positivity
  have hV : 0 ≤ claim14_5VProduct S D := by
    simpa [claim14_5VProduct, suzukiVProduct] using (suzukiVProduct_pos S D).le
  calc
    1 ≤ claim14_5VProduct S D *
        ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := hlocalFactor
    _ ≤ claim14_5VProduct S D *
        ((Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
          (Real.log D) ^ (-Δ)) := by
      dsimp [R] at hscaleR
      exact mul_le_mul_of_nonneg_left hscaleR hV
    _ = _ := by ring
/-- Final high-coordinate `(14.6)` scalar absorption.  Unlike an actual-bound
wrapper, this statement exposes the complete numerical comparison: the finite
Euler reciprocal (through `claim14_5VProduct`), the moving `sourceSigma`, all
logarithmic powers, and the uniform linear loss `C*s` from Proposition 13.1(ii).
The hypotheses `hL1`, `hsourceLarge`, and `hLprod` are precisely the already
proved Lemma-14.3 high-coordinate transition conditions; the only eventual
work left here is the source-small-`D` absorption, uniformly in `D` and `s`. -/
private theorem claim145_caseA_highS_habsorb_eventually_uniform_in_S
    {d Δ C1 Θ C : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ suzukiSourceL D K →
      Real.exp 1 * suzukiSourceL D K ≤ s - 2 →
      suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s) →
      Real.exp
          (suzukiSourceL D K + (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
        claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) := by
  filter_upwards [claim145_caseA_highS_log_gain_with_constant_eventually
      (d := d) (C1 := C1) (Θ := Θ) (A := C + 3 + Real.log 2)
      hC1 hΘ hgap,
    claim145_caseA_highS_front_factor_eventually_uniform_in_S hC1 hΘ hΔ0 hΔ1 hgap,
    claim145_caseA_highS_log_relation_eventually]
      with K hgainK hfrontK hrelK
  refine ⟨hgainK.1, ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall hL1 hsourceLarge hLprod
  have hlogrel : Real.log K ≤ 4 * Real.log s := hrelK.2 s hsqrt
  have hgain' := hgainK.2 D s hD hs hsqrt hlogrel hsmall
  have hexp := claim145_caseA_highS_exp_le_profile
    (D := D) (K := K) (s := s) (d := d) (C := C)
    (by linarith) (by linarith) hs hL1 hsourceLarge hLprod hgain'
  have hfront := hfrontK.2 S D s hlocal hD hs hsqrt hsmall
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have htail0 : 0 ≤ (1 + s ^ d / Real.log D) ^ s *
      proposition131iiLowerProfile C s := by
    exact mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.exp_pos _).le
  calc
    _ ≤ (1 + s ^ d / Real.log D) ^ s *
        proposition131iiLowerProfile C s := hexp
    _ ≤ (claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          s * (Real.log D) ^ (-Δ)) *
        ((1 + s ^ d / Real.log D) ^ s *
          proposition131iiLowerProfile C s) := by
      calc
        _ = 1 * ((1 + s ^ d / Real.log D) ^ s *
            proposition131iiLowerProfile C s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfront htail0
    _ = _ := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
/-- Uniform high-coordinate threshold ensuring that the ambient Lemma-14.3
source parameter lies in the decreasing floor-tail regime.  This stronger
ambient form is exactly what the scalar absorption theorem consumes; the
natural-ceiling source is then smaller by `suzukiSourceL_natCeil_rpow_le`. -/
private theorem claim145_caseA_highS_sourceLarge_eventually
    {C1 Θ : ℝ} (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2 := by
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  let B : ℝ := Real.exp 1 * A + 2
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hB : 0 < B := by dsimp [B]; positivity
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (B + 1) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hlo] with K hK3 hlogK1 hloK
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpow0 : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK0.le _
  change |Real.log K ^ (2 : ℝ)| ≤
    1 / (B + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpow0,
    ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hB.le
  have hfrac : B * (1 / (B + 1)) ≤ 1 := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact (div_le_one (by positivity : 0 < B + 1)).2 (by linarith)
  have hroot : B * (Real.log K) ^ 2 ≤ Real.sqrt K := by
    calc
      B * (Real.log K) ^ 2 ≤
          (B * (1 / (B + 1))) * Real.sqrt K := by nlinarith
      _ ≤ 1 * Real.sqrt K := mul_le_mul_of_nonneg_right hfrac hsqrt0
      _ = Real.sqrt K := one_mul _
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hsmall
  have hLD := claim145_caseA_highS_sourceL_le_logK
    (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
    (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
  have hmain : Real.exp 1 * suzukiSourceL (D : ℝ) K + 2 ≤
      Real.sqrt K / Real.log K := by
    apply (le_div_iff₀ hlogK).2
    have hA0 : 0 ≤ A := hA.le
    have hlogK0 : 0 ≤ Real.log K := hlogK.le
    have hLD' : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
        Real.exp 1 * A * Real.log K := by
      calc
        Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
            Real.exp 1 * (A * Real.log K) :=
          mul_le_mul_of_nonneg_left hLD (Real.exp_pos 1).le
        _ = Real.exp 1 * A * Real.log K := by ring
    have hleft :
        (Real.exp 1 * suzukiSourceL (D : ℝ) K + 2) * Real.log K ≤
          B * (Real.log K) ^ 2 := by
      dsimp [B]
      nlinarith
    exact hleft.trans hroot
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
/-- The high-coordinate cutoff `sqrt K / log K` eventually exceeds any fixed
Section-13 threshold.  The threshold is chosen before all later parameters. -/
private theorem claim145_sqrt_div_log_eventually_ge (M : ℝ) :
    ∀ᶠ K : ℝ in atTop, max M 4 ≤ Real.sqrt K / Real.log K := by
  let A : ℝ := max M 4
  have hA : 0 ≤ A := by dsimp [A]; exact le_trans (by norm_num) (le_max_right M 4)
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (A + 1) by positivity)
  filter_upwards [hlo, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with K hloK hlogK1 hK0
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  change |Real.log K ^ (1 : ℝ)| ≤
    1 / (A + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_one, abs_of_nonneg hlogK.le,
    abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hA
  have hfrac : A * (1 / (A + 1)) ≤ 1 := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact (div_le_one (by positivity : 0 < A + 1)).2 (by linarith)
  have hmain : A * Real.log K ≤ Real.sqrt K := by
    calc
      A * Real.log K ≤ (A * (1 / (A + 1))) * Real.sqrt K := by
        nlinarith
      _ ≤ 1 * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg K)
      _ = Real.sqrt K := one_mul _
  exact (le_div_iff₀ hlogK).2 hmain
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators
open Filter Topology Asymptotics
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_claim145_caseA_highS_actual_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 1 := by
  obtain ⟨C, M, hC, hM3, hprop⟩ :=
    proposition131iiUniformQuantitativeLower_of_source hH
  have hsource := claim145_caseA_highS_sourceLarge_eventually hC1 hΘ
  have habsorb := claim145_caseA_highS_habsorb_eventually_uniform_in_S
    (d := d) (Δ := Δ) (C1 := C1) (Θ := Θ) (C := C)
      hC1 hΘ hΔ0 hΔ1 hgap
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hcoordinate := claim145_sqrt_div_log_eventually_ge (max M (Real.exp A / 3))
  have hclosed : ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧
      ∀ (S : BoundingSieve) (N D : ℕ) (s : ℝ),
        HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s 1 := by
    filter_upwards [hsource, habsorb, hcoordinate,
      eventually_ge_atTop (3 : ℝ)] with K hsourceK habsorbK hcoordinateK hK3
    refine ⟨hsourceK.1, ?_⟩
    intro S N D s hlocal hD hs hsqrt hsmall
    have hs4 : 4 ≤ s :=
      (le_max_right (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt)
    have hMs : M ≤ s :=
      (le_max_left M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hexpAs : Real.exp A / 3 ≤ s :=
      (le_max_right M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hsourceLarge := hsourceK.2 D s hD hs hsqrt hsmall
    have hL1 : 1 ≤ suzukiSourceL (D : ℝ) K := by
      have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogD : Real.log 2 ≤ Real.log (D : ℝ) :=
        Real.strictMonoOn_log.monotoneOn (show (0 : ℝ) < 2 by norm_num)
          (lt_of_lt_of_le (by norm_num) hDreal) hDreal
      have hfirst : 0 ≤ Real.log (Real.log (D : ℝ) / Real.log 2) := by
        exact Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogD))
      have hlog2le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hK0 : 0 ≤ K := by linarith
      have hKdiv : K ≤ K / Real.log 2 := by
        exact (le_div_iff₀ hlog2).2 (mul_le_of_le_one_right hK0 hlog2le)
      have hexp : Real.exp 1 ≤ 1 + K / Real.log 2 := by
        linarith [Real.exp_one_lt_three]
      have hsecond : 1 ≤ Real.log (1 + K / Real.log 2) := by
        simpa only [Real.log_exp] using
          Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
            ((Real.exp_pos 1).trans_le hexp) hexp
      unfold suzukiSourceL
      linarith
    have hLprod : suzukiSourceL (D : ℝ) K ≤
        Real.log (3 * K) * Real.log (3 * s) := by
      have hlogK1 : 1 ≤ Real.log K := by
        have hexpK : Real.exp 1 ≤ K := le_trans Real.exp_one_lt_three.le hK3
        simpa only [Real.log_exp] using
          Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
            ((Real.exp_pos 1).trans_le hexpK) hexpK
      have hLD := claim145_caseA_highS_sourceL_le_logK
        (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
        (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
      have hexpAle : Real.exp A ≤ 3 * s := by nlinarith
      have hAlog : A ≤ Real.log (3 * s) := by
        simpa only [Real.log_exp] using
          Real.strictMonoOn_log.monotoneOn (Real.exp_pos A)
            ((Real.exp_pos A).trans_le hexpAle) hexpAle
      have hlogK0 : 0 ≤ Real.log K := zero_le_one.trans hlogK1
      have hlog3s0 : 0 ≤ Real.log (3 * s) :=
        Real.log_nonneg (by nlinarith)
      have hlogK3 : Real.log K ≤ Real.log (3 * K) := by
        have hKpos : 0 < K := by linarith
        exact Real.strictMonoOn_log.monotoneOn hKpos
          (show 0 < 3 * K by nlinarith) (by nlinarith)
      calc
        suzukiSourceL (D : ℝ) K ≤ A * Real.log K := by simpa [A] using hLD
        _ ≤ Real.log (3 * s) * Real.log K :=
          mul_le_mul_of_nonneg_right hAlog hlogK0
        _ ≤ Real.log (3 * s) * Real.log (3 * K) :=
          mul_le_mul_of_nonneg_left hlogK3 hlog3s0
        _ = Real.log (3 * K) * Real.log (3 * s) := by ring
    have hscalar := habsorbK.2 S (D : ℝ) s hlocal
      (by exact_mod_cast hD) hs4 hsqrt hsmall hL1 hsourceLarge hLprod
    exact suzukiLemma14_3_le_claim145Scale_of_scalar_at
      (σ := sourceSigma (D : ℝ) d) (C := C) (M := M) (C145 := 1)
      S H hlocal hD (sourceSigma_pos_of_nat_two_le hD) hs hMs
      (by linarith) (by norm_num) hprop hsourceLarge
      (by simpa only [one_mul] using hscalar)
  rcases eventually_atTop.1 hclosed with ⟨K0, hK0⟩
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro S K N D s hK hlocal hD hs hsqrt hsmall
  exact (hK0 K ((le_max_right 2 K0).trans hK)).2 S N D s
    hlocal hD hs hsqrt hsmall
