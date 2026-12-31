/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S`, Prove2Me theorem 6421619a-9056-577a-85a3-14ca1fbcb084
  https://prove2.me/theorems/6421619a-9056-577a-85a3-14ca1fbcb084
Submission 7c6a12c2-e727-426e-a306-4d980e94ce79 by bm,
  submitted 2026-12-23 07:38 UTC, accepted 2026-12-23 07:40 UTC.
Statement by bm, published 2026-12-23 07:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S`;
  34 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiQu_92830bf53f1e
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Small_96c9f1e1084a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022CanonicalKernel
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1022Down_8571b545bdfb
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma143FullTail
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition1023Phase
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition131iiLowerFinal
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition13_33aebe9a8060
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13BridgeAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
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
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
namespace ErrorSign
end ErrorSign
/-- The shared exponential base is positive on every source range below. -/
private lemma errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)
/-- Positivity of `E_N` from the currently available finite/Section-13 layer
positivity data. -/
private theorem errorEnvelope_nonneg
    (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
    (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    0 ≤ errorEnvelope H N D d s := by
  unfold errorEnvelope
  have hbase : 0 ≤ 1 + s ^ d / Real.log D := (errorBase_pos hD hs).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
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
/-- For `D ≥ 2` and `s ≥ 2`, the natural ceiling of `D^(1/s)` is still at most
`D`.  Thus the ceiling does not force the Lemma-14.1 logarithmic parameter to be
evaluated beyond `D`. -/
private theorem claim145_natCeil_rpow_le
    {D : ℕ} {s : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ (1 : ℝ) := by
    have : 1 ≤ s := by linarith
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this)
  have hrpow : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDR hexp
  have hrpowD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using hrpow
  exact Nat.ceil_le.mpr hrpowD
/-- Monotonicity of the explicit Lemma-14.1 source parameter on the range where
both inner logarithms are positive. -/
private theorem suzukiSourceL_mono
    {x y K : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    suzukiSourceL x K ≤ suzukiSourceL y K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
  have hquotxy : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 := by
    exact div_le_div_of_nonneg_right hlogxy hlog2.le
  have hquotx : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos hx) hlog2
  have hquoty : 0 < Real.log y / Real.log 2 := hquotx.trans_le hquotxy
  unfold suzukiSourceL
  gcongr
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
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
private lemma caseA_lowerProfile_eventually_one
    {q : ℕ} {d C : ℝ} (hq : 2 ≤ q) (hd : 2 < d) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ (1 + x ^ d / Real.log (q : ℝ)) ^ x * x *
        proposition131iiLowerProfile C x := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hd2 : 0 < d - 2 := by linarith
  let A : ℝ := (C + Real.log (Real.log (q : ℝ))) / (d - 2)
  filter_upwards [eventually_ge_atTop (12 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop A] with x hx hlogA
  have hx0 : 0 < x := by linarith
  have hxhalf : 0 < x / 2 := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have hlogxhalf := Real.log_le_sub_one_of_pos hxhalf
  have hlogx : Real.log x ≤ x / 2 := by
    rw [show x = (x / 2) * 2 by ring, Real.log_mul (ne_of_gt hxhalf) (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hlog3x : Real.log (3 * x) ≤ x := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hx0)]
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3xpos : 0 < Real.log (3 * x) := Real.log_pos (by nlinarith)
  have hloglog : Real.log (Real.log (3 * x)) ≤ Real.log x :=
    Real.log_le_log hlog3xpos hlog3x
  have hconst : C + Real.log (Real.log (q : ℝ)) ≤
      (d - 2) * Real.log x := by
    have hm := mul_le_mul_of_nonneg_left hlogA hd2.le
    dsimp [A] at hm
    field_simp [ne_of_gt hd2] at hm
    linarith
  have hexponent : 0 ≤
      x * (d * Real.log x - Real.log (Real.log (q : ℝ))) + Real.log x +
        (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) := by
    have hx1 : 1 ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hloglog hconst) hx0.le]
  have hbase : x ^ d / Real.log (q : ℝ) ≤
      1 + x ^ d / Real.log (q : ℝ) := by linarith
  have hquotpos : 0 < x ^ d / Real.log (q : ℝ) := by positivity
  have hbasepos : 0 < 1 + x ^ d / Real.log (q : ℝ) := by linarith
  have hpow : (x ^ d / Real.log (q : ℝ)) ^ x ≤
      (1 + x ^ d / Real.log (q : ℝ)) ^ x :=
    Real.rpow_le_rpow hquotpos.le hbase hx0.le
  have hform :
      (x ^ d / Real.log (q : ℝ)) ^ x * x *
          proposition131iiLowerProfile C x =
        Real.exp
          (x * (d * Real.log x - Real.log (Real.log (q : ℝ))) + Real.log x +
            (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x)) := by
    unfold proposition131iiLowerProfile
    rw [Real.rpow_def_of_pos hquotpos, Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx0 d))
      (ne_of_gt hlogq), Real.log_rpow hx0 d]
    calc
      Real.exp ((d * Real.log x - Real.log (Real.log (q : ℝ))) * x) * x *
          Real.exp (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) =
        Real.exp ((d * Real.log x - Real.log (Real.log (q : ℝ))) * x) *
          Real.exp (Real.log x) *
            Real.exp (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) := by
              rw [Real.exp_log hx0]
      _ = _ := by
        repeat' rw [← Real.exp_add]
        congr 1; ring
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp _ := Real.exp_le_exp.mpr hexponent
    _ = (x ^ d / Real.log (q : ℝ)) ^ x * x *
        proposition131iiLowerProfile C x := hform.symm
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hx0.le)
        (Real.exp_pos _).le
private lemma section13Hat_uniform_pos_on_compact
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {M : ℝ} (hM : 2 ≤ M) :
    ∃ e : ℝ, 0 < e ∧ ∀ sign x, x ∈ Set.Icc (2 : ℝ) M → e ≤ H.T sign x := by
  have hcont (sign : ErrorSign) :
      ContinuousOn (H.T sign) (Set.Icc (2 : ℝ) M) :=
    (hH.continuous sign).mono (by intro x hx; exact hx.1.trans_lt' (by norm_num))
  have hne : (Set.Icc (2 : ℝ) M).Nonempty := Set.nonempty_Icc.mpr hM
  obtain ⟨xp, hxp, hp⟩ := isCompact_Icc.exists_isMinOn hne (hcont .plus)
  obtain ⟨xm, hxm, hm⟩ := isCompact_Icc.exists_isMinOn hne (hcont .minus)
  let e := min (H.T .plus xp) (H.T .minus xm)
  have hep : 0 < H.T .plus xp := hH.positive .plus xp (by linarith [hxp.1])
  have hem : 0 < H.T .minus xm := hH.positive .minus xm (by linarith [hxm.1])
  refine ⟨e, lt_min hep hem, ?_⟩
  intro sign x hx
  cases sign with
  | plus => exact (min_le_left _ _).trans (hp hx)
  | minus => exact (min_le_right _ _).trans (hm hx)
private lemma exists_caseA_errorEnvelope_lower_for_fixed_q
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 2 < d) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (depth : ℕ) (coord : ℝ),
      2 ≤ coord → e0 ≤ errorEnvelope H depth (q : ℝ) d coord := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C, M0, hC, hM0, hprop⟩
  have hgrowth := caseA_lowerProfile_eventually_one (q := q) (C := C) hq hd
  rcases eventually_atTop.1 hgrowth with ⟨R, hR⟩
  let M : ℝ := max M0 (max R 2)
  have hM2 : 2 ≤ M := (le_max_right R 2).trans (le_max_right M0 (max R 2))
  obtain ⟨e, he, heLower⟩ := section13Hat_uniform_pos_on_compact hH.toSection13HatContract hM2
  let e0 : ℝ := min 1 (2 * e)
  have he0 : 0 < e0 := lt_min (by norm_num) (by positivity)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  refine ⟨e0, he0, ?_⟩
  intro depth coord hcoord
  have hcoord0 : 0 < coord := by linarith
  have hbase : 1 ≤ 1 + coord ^ d / Real.log (q : ℝ) := by
    have : 0 ≤ coord ^ d / Real.log (q : ℝ) := by positivity
    linarith
  have hbasepow : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord :=
    Real.one_le_rpow hbase hcoord0.le
  by_cases hcoordM : M ≤ coord
  · have hprof : proposition131iiLowerProfile C coord ≤ H.T (ErrorSign.ofDepth depth) coord :=
      hprop _ _ ((le_max_left M0 (max R 2)).trans hcoordM)
    have hone : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        proposition131iiLowerProfile C coord :=
      hR coord ((le_max_left R 2).trans ((le_max_right M0 (max R 2)).trans hcoordM))
    have hEnvelope : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        H.T (ErrorSign.ofDepth depth) coord :=
      hone.trans (mul_le_mul_of_nonneg_left hprof
        (mul_nonneg (zero_le_one.trans hbasepow) hcoord0.le))
    unfold errorEnvelope Section13HatLayers.kappaHat
    norm_num [Real.rpow_one]
    exact (min_le_left _ _).trans hEnvelope
  · have hcompact : coord ∈ Set.Icc (2 : ℝ) M := ⟨hcoord, le_of_not_ge hcoordM⟩
    have hT := heLower (ErrorSign.ofDepth depth) coord hcompact
    have hTx : 2 * e ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        H.T (ErrorSign.ofDepth depth) coord := by
      have hpow0 : 0 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord :=
        zero_le_one.trans hbasepow
      have hmul := mul_le_mul hbasepow hT he.le hpow0
      calc
        2 * e ≤ coord * e := mul_le_mul_of_nonneg_right hcoord he.le
        _ ≤ coord * ((1 + coord ^ d / Real.log (q : ℝ)) ^ coord *
            H.T (ErrorSign.ofDepth depth) coord) :=
          mul_le_mul_of_nonneg_left (by simpa using hmul) hcoord0.le
        _ = _ := by ring
    unfold errorEnvelope Section13HatLayers.kappaHat
    norm_num [Real.rpow_one]
    exact (min_le_right _ _).trans hTx
/-- Fixed-quotient scalar comparison with its coefficient chosen before the
varying sieve.  Uniformity is paid by the local-product hypothesis at `K`. -/
private lemma exists_caseA_scalar_constant_for_fixed_q_uniform_in_S
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    {q : ℕ} (hq : 2 ≤ q) {d Δ K : ℝ} (hd : 2 < d) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve),
      HasDimensionOneLocalProductBound S K →
      ∀ (n p : ℕ) (x : ℝ),
      p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
      suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
            ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (p : ℝ) K) ≤
        A * claim14_5Scale S H n (q : ℝ) d Δ
          (sourceSigma (q : ℝ) d) K x := by
  obtain ⟨e0, he0, hEnvelopeLower⟩ :=
    exists_caseA_errorEnvelope_lower_for_fixed_q H hH hq hd
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hsigma : 0 < sourceSigma (q : ℝ) d := sourceSigma_pos_of_nat_two_le hq
  let Rq : ℝ := (Real.log (q : ℝ) / Real.log 2) * (1 + K / Real.log 2)
  have hRq : 0 < Rq := by dsimp [Rq]; positivity
  let B0 : ℝ := (1 / Rq) *
      (Real.exp (Real.sqrt K) / (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) *
      e0 * (Real.log (q : ℝ)) ^ (-Δ)
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  let Lq : ℝ := suzukiSourceL (q : ℝ) K
  let A : ℝ := Real.exp (2 * Lq) / B0
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro S hlocal n p x hp hx
  have hx0 : 0 < x := by linarith
  have hpq : p ≤ q := by rw [hp]; exact claim145_natCeil_rpow_le hq hx
  have hp2 : 2 ≤ p := by
    rw [hp]
    have hpow : (1 : ℝ) < (q : ℝ) ^ (1 / x) :=
      Real.one_lt_rpow hq1 (one_div_pos.mpr hx0)
    have : 1 < ⌈(q : ℝ) ^ (1 / x)⌉₊ := (Nat.lt_ceil).mpr (by simpa using hpow)
    omega
  let Lp : ℝ := suzukiSourceL (p : ℝ) K
  have hLp : 0 < Lp := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (p : ℝ) by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast hp2)
    have hfirst : 0 ≤ Real.log (Real.log (p : ℝ) / Real.log 2) :=
      Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogp))
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hK hlog2
      linarith
    dsimp [Lp, suzukiSourceL]
    linarith
  have hLpq : Lp ≤ Lq := by
    dsimp [Lp, Lq]
    exact suzukiSourceL_mono (by exact_mod_cast (show 1 < p by omega))
      (by exact_mod_cast hpq)
  have hleft :
      Lp ^ (⌊x - 2⌋₊ + 1) / (((⌊x - 2⌋₊ + 1).factorial : ℕ) : ℝ) *
          Real.exp Lp ≤ Real.exp (2 * Lq) := by
    have hterm := Real.pow_div_factorial_le_exp Lp hLp.le (⌊x - 2⌋₊ + 1)
    calc
      _ ≤ Real.exp Lp * Real.exp Lp :=
        mul_le_mul_of_nonneg_right hterm (Real.exp_pos Lp).le
      _ = Real.exp (2 * Lp) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * Lq) := Real.exp_le_exp.mpr (by linarith)
  have hEnvelope : e0 ≤ errorEnvelope H n (q : ℝ) d x :=
    hEnvelopeLower n x hx
  have hVlower : 1 / Rq ≤ claim14_5VProduct S (q : ℝ) := by
    apply (div_le_iff₀ hRq).2
    simpa [Rq, mul_comm, mul_left_comm, mul_assoc] using
      (claim14_5VProduct_lower_of_localProduct
        (S := S) (D := (q : ℝ)) (K := K) (by exact_mod_cast hq) hlocal)
  have hscale : B0 ≤ claim14_5Scale S H n (q : ℝ) d Δ
      (sourceSigma (q : ℝ) d) K x := by
    unfold claim14_5Scale
    dsimp [B0]
    have hrest : 0 ≤ Real.exp (Real.sqrt K) /
        (Real.log (q : ℝ) * sourceSigma (q : ℝ) d) := by positivity
    have htail : 0 ≤ (Real.log (q : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlogq.le _
    have hV0 : 0 ≤ claim14_5VProduct S (q : ℝ) :=
      (show 0 ≤ 1 / Rq by positivity).trans hVlower
    calc
      (1 / Rq) * (Real.exp (Real.sqrt K) /
          (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) * e0 *
          (Real.log (q : ℝ)) ^ (-Δ) ≤
        claim14_5VProduct S (q : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) * e0 *
          (Real.log (q : ℝ)) ^ (-Δ) := by gcongr
      _ ≤ claim14_5VProduct S (q : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) *
          errorEnvelope H n (q : ℝ) d x *
          (Real.log (q : ℝ)) ^ (-Δ) := by gcongr
  calc
    _ ≤ Real.exp (2 * Lq) := by simpa [Lp] using hleft
    _ = A * B0 := by dsimp [A]; field_simp [ne_of_gt hB0]
    _ ≤ A * claim14_5Scale S H n (q : ℝ) d Δ
        (sourceSigma (q : ℝ) d) K x := mul_le_mul_of_nonneg_left hscale hA.le
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (Dmin : ℕ) {d Δ K C1 ΘK : ℝ} (hd : 2 < d) (hK : 0 < K)
    (hCaseA_lt : ∀ q : ℕ, 2 ≤ q →
      Real.log (q : ℝ) ≤ C1 * K ^ ΘK → q < Dmin) :
    ∃ C145 : ℝ, 0 < C145 ∧ ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      Claim145SmallDCaseAScalarComparison S H d Δ C145 K C1 ΘK := by
  classical
  let Aq : ℕ → ℝ := fun q => if hq : 2 ≤ q then
    Classical.choose
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq (Δ := Δ) hd hK)
    else 0
  have hAq_pos : ∀ q : ℕ, 2 ≤ q → 0 < Aq q := by
    intro q hq
    dsimp only [Aq]
    rw [dif_pos hq]
    exact (Classical.choose_spec
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq
        (Δ := Δ) hd hK)).1
  have hAq_bound : ∀ q : ℕ, 2 ≤ q → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K → ∀ (n p : ℕ) (x : ℝ),
      p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
      suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
            ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (p : ℝ) K) ≤
        Aq q * claim14_5Scale S H n (q : ℝ) d Δ
          (sourceSigma (q : ℝ) d) K x := by
    intro q hq
    dsimp only [Aq]
    rw [dif_pos hq]
    exact (Classical.choose_spec
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq
        (Δ := Δ) hd hK)).2
  let C145 : ℝ := 1 + ∑ q ∈ Finset.Ico 2 Dmin, Aq q
  have hsum0 : 0 ≤ ∑ q ∈ Finset.Ico 2 Dmin, Aq q := by
    apply Finset.sum_nonneg
    intro q hq
    exact (hAq_pos q (Finset.mem_Ico.mp hq).1).le
  have hC145 : 0 < C145 := by dsimp [C145]; linarith
  refine ⟨C145, hC145, ?_⟩
  intro S hlocal n q p x hq hp hx hsmall
  have hqD : q < Dmin := hCaseA_lt q hq hsmall
  have hterm : Aq q ≤ ∑ a ∈ Finset.Ico 2 Dmin, Aq a := by
    apply Finset.single_le_sum
    · intro a ha
      exact (hAq_pos a (Finset.mem_Ico.mp ha).1).le
    · simp [hq, hqD]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hscale0 : 0 ≤ claim14_5Scale S H n (q : ℝ) d Δ
      (sourceSigma (q : ℝ) d) K x := by
    have hx0 : 0 < x := by linarith
    have hsigma : 0 < sourceSigma (q : ℝ) d := sourceSigma_pos_of_nat_two_le hq
    have hE : 0 ≤ errorEnvelope H n (q : ℝ) d x :=
      errorEnvelope_nonneg H n hq1 hx0.le
        (hH.toSection13HatContract.positive _ x hx0).le
    unfold claim14_5Scale
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (suzukiVProduct_pos S (q : ℝ)).le
          (div_nonneg (Real.exp_pos _).le (mul_pos hlogq hsigma).le)) hE)
      (Real.rpow_nonneg hlogq.le _)
  exact (hAq_bound q hq S hlocal n p x hp hx).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C145]; linarith) hscale0)
