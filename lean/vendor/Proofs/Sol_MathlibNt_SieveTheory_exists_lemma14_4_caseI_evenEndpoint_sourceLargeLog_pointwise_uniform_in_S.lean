/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S`, Prove2Me theorem bc2e7706-8a2d-524a-b20a-daabd156d747
  https://prove2.me/theorems/bc2e7706-8a2d-524a-b20a-daabd156d747
Submission 5c8a0840-904d-4745-b25f-acb4794d324c by bm,
  submitted 2026-12-23 07:51 UTC, accepted 2026-12-23 07:53 UTC.
Statement by bm, published 2026-12-23 07:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S`;
  73 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiQu_92830bf53f1e
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1053NonCircular
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1055SourceExpansion
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEquation1055U_609443a388ee
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma1028FirstCrossing
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIAbsorption
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIGeometryPacket
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseISuccessor
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_309de128a3fd
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_bd7e0f8b859a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Expli_84ed73e343ba
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144IHInstantiation
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Movin_6510ac96c0af
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Remainder1423
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma12NatCeil
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144SigmaTwoDichotomy
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition13_cadd22e61ef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13BridgeAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PQBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13PairingComparison
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiVnSemanticResolution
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
import Theorems.Thm_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_eventually_claim14_6_full_internal_at_sourceSigma
import Theorems.Thm_MathlibNt_SieveTheory_caseI1423EndpointSourceBounds_evenEndpoint_explicit
import Theorems.Thm_MathlibNt_SieveTheory_caseI_evenEndpointSigma11Edge
import Theorems.Thm_MathlibNt_SieveTheory_claim145_caseB_sigmaZero_uniform_even_in_S
import Theorems.Thm_MathlibNt_SieveTheory_evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
import Theorems.Thm_MathlibNt_SieveTheory_eventually_caseI_errorEnvelope_transport_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
import Theorems.Thm_MathlibNt_SieveTheory_exists_sigmaTwelve_internal_contraction_binderUniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer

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
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
namespace ErrorSign
@[simp] private theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]
@[simp] private theorem ofDepth_of_even {N : ℕ} (hN : Even N) : ofDepth N = .minus := by
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
  simp [ofDepth, hnodd]
/-- Passing from `N` to `N-1` reverses the sign. -/
private theorem ofDepth_pred_eq_opposite {N : ℕ} (hN : 1 ≤ N) :
    ofDepth (N - 1) = (ofDepth N).opposite := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hPredOdd : Odd (N - 1) := by
      obtain ⟨k, hk⟩ := hEven
      have hkpos : 0 < k := by omega
      refine ⟨k - 1, ?_⟩
      omega
    simp [ofDepth_of_even hEven, ofDepth_of_odd hPredOdd, opposite]
  · have hPredEven : Even (N - 1) := by
      obtain ⟨k, hk⟩ := hOdd
      refine ⟨k, ?_⟩
      omega
    simp [ofDepth_of_odd hOdd, ofDepth_of_even hPredEven, opposite]
end ErrorSign
/-- Algebraic parity normalization preceding (14.13): the inherited depth
`N-1` uses the sign opposite to depth `N`. -/
private theorem equation14_13_source_normalization
    (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N) (x d s : ℝ) :
    errorEnvelope H (N - 1) x d (s - 1) =
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) *
        (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) := by
  unfold errorEnvelope Section13HatLayers.kappaHat
  rw [ErrorSign.ofDepth_pred_eq_opposite hN]
  norm_num [Real.rpow_one]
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
/-- Positivity of `Λ_ε^±` on the range used in Claim 14.6. -/
private theorem lambda_nonneg
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hT : 0 ≤ H.T sign t) :
    0 ≤ lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 ≤ t + ε := add_nonneg ht hε
  have hbase : 0 ≤ 1 + (t + ε) ^ d / Real.log D := (errorBase_pos hD hte).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg ht _)) hT
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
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
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
/-- The logarithmic coordinate of a natural carrier lies in the source range
needed in (14.13). -/
private theorem carrier_logRatio_range {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
    1 < Real.log (D : ℝ) / Real.log (p : ℝ) ∧
      Real.log (D : ℝ) / Real.log (p : ℝ) ≤
        Real.log (D : ℝ) / Real.log 2 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hDp' : (p : ℝ) < (D : ℝ) := by
    exact_mod_cast (show p < D by omega)
  have hD1 : 1 < (D : ℝ) := hp1.trans hDp'
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlogpD : Real.log (p : ℝ) < Real.log (D : ℝ) :=
    Real.strictMonoOn_log (show (p : ℝ) ∈ Ioi 0 from hp0)
      (show (D : ℝ) ∈ Ioi 0 from zero_lt_one.trans hD1) hDp'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2p : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (p : ℝ) ∈ Ioi 0 from hp0)
      (by exact_mod_cast hp)
  constructor
  · exact (one_lt_div hlogp).2 hlogpD
  · exact div_le_div_of_nonneg_left hlogD.le hlog2 hlog2p
/-- The real-variable algebra and monotonicity immediately preceding source
(14.13).  The two logarithm identities say `log D = s log p` and
`log x = (s-1) log p`; they are kept abstract here so the natural carrier
specialization below does not hide the source calculation. -/
private theorem claim14_13_pointwise_of_log_coordinates
    (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N)
    {D d Δ s x ℓ : ℝ}
    (hℓ : 0 < ℓ) (hs : 1 < s) (hd : 1 < d) (_hΔ : 0 < Δ)
    (hlogD : Real.log D = ℓ * s)
    (hlogx : Real.log x = ℓ * (s - 1))
    (hT : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1)) :
    Claim14_13PointwisePremise H N D d Δ s x := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht : 0 < s - 1 := sub_pos.mpr hs
  have hd0 : 0 ≤ d - 1 := by linarith
  have hlogD0 : 0 < Real.log D := by rw [hlogD]; positivity
  have hlogx0 : 0 < Real.log x := by rw [hlogx]; positivity
  have htpow : (s - 1) ^ (d - 1) ≤ s ^ (d - 1) :=
    Real.rpow_le_rpow ht.le (by linarith) hd0
  have ht_d : (s - 1) ^ d = (s - 1) ^ (d - 1) * (s - 1) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (d - 1)
  have hs_d : s ^ d = s ^ (d - 1) * s := by
    simpa only [sub_add_cancel] using Real.rpow_add_one hs0.ne' (d - 1)
  have hquot :
      (s - 1) ^ d / Real.log x ≤ s ^ d / Real.log D := by
    rw [div_le_div_iff₀ hlogx0 hlogD0, ht_d, hs_d, hlogD, hlogx]
    have hcommon : 0 ≤ (s - 1) * ℓ * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_right htpow hcommon]
  have hbase :
      1 + (s - 1) ^ d / Real.log x ≤ 1 + s ^ d / Real.log D := by
    linarith
  have hbase0 : 0 ≤ 1 + (s - 1) ^ d / Real.log x := by
    have : 0 ≤ (s - 1) ^ d / Real.log x :=
      div_nonneg (Real.rpow_nonneg ht.le _) hlogx0.le
    linarith
  have hbasePow :
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ (s - 1) :=
    Real.rpow_le_rpow hbase0 hbase ht.le
  have hcore :
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) *
          ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) ≤
        (1 + s ^ d / Real.log D) ^ (s - 1) *
          ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) :=
    mul_le_mul_of_nonneg_right hbasePow (mul_nonneg ht.le hT)
  have hlog_relation :
      Real.log x = Real.log D * ((s - 1) / s) := by
    rw [hlogD, hlogx]
    field_simp
  have hratio0 : 0 ≤ (s - 1) / s := (div_pos ht hs0).le
  have hfactor :
      (Real.log x) ^ (-Δ) =
        (Real.log D) ^ (-Δ) * (s / (s - 1)) ^ Δ := by
    rw [hlog_relation, Real.mul_rpow hlogD0.le hratio0]
    congr 1
    rw [Real.rpow_neg hratio0, Real.div_rpow ht.le hs0.le,
      Real.div_rpow hs0.le ht.le]
    have htΔ : 0 < (s - 1) ^ Δ := Real.rpow_pos_of_pos ht _
    have hsΔ : 0 < s ^ Δ := Real.rpow_pos_of_pos hs0 _
    field_simp
  have hrest :
      0 ≤ (Real.log D) ^ (-Δ) * (s / (s - 1)) ^ Δ :=
    mul_nonneg (Real.rpow_nonneg hlogD0.le _) (Real.rpow_nonneg (div_pos hs0 ht).le _)
  unfold Claim14_13PointwisePremise
  rw [equation14_13_source_normalization H hN, hfactor]
  unfold qD Section13HatLayers.kappaHat
  norm_num [Real.rpow_one]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hcore hrest
/-- Source (14.13), internalized for a natural carrier prime/cutoff `p` before
any natural-ceiling displacement is introduced. -/
private theorem claim14_13_pointwise_carrier
    (H : Section13HatLayers) {N D p : ℕ} {d Δ : ℝ}
    (hN : 1 ≤ N) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
    (hd : 1 < d) (hΔ : 0 < Δ)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth (N - 1))
      (Real.log (D : ℝ) / Real.log (p : ℝ) - 1)) :
    Claim14_13PointwisePremise H N (D : ℝ) d Δ
      (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
  have hrange := carrier_logRatio_range hp hDp
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hD0 : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast (show 0 < D by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hlogDcoord :
      Real.log (D : ℝ) = Real.log (p : ℝ) *
        (Real.log (D : ℝ) / Real.log (p : ℝ)) := by
    field_simp
  have hlogxcoord :
      Real.log ((D : ℝ) / (p : ℝ)) = Real.log (p : ℝ) *
        (Real.log (D : ℝ) / Real.log (p : ℝ) - 1) := by
    rw [Real.log_div hD0.ne' hp0.ne']
    field_simp
  have hTopp : 0 ≤ H.T (ErrorSign.ofDepth N).opposite
      (Real.log (D : ℝ) / Real.log (p : ℝ) - 1) := by
    rw [← ErrorSign.ofDepth_pred_eq_opposite hN]
    exact hT
  exact claim14_13_pointwise_of_log_coordinates H hN hlogp hrange.1 hd hΔ
    hlogDcoord hlogxcoord hTopp
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
@[simp] private theorem suzukiSourceV_one (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p := rfl
/-- Correct total recurrence: the outer source carrier cannot be erased
without the Section 14 domain/support hypotheses. -/
private theorem suzukiSourceV_succ_of_pos
    (S : BoundingSieve) {n : ℕ} (hn : 0 < n) (D z : ℕ) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrier (n + 1) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rfl
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
@[simp] private theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl
/-- The elementary support cutoff used to erase Suzuki's lower outer cutoff.
It includes the natural boundary with `≤`: strictness comes from `p < z`. -/
private theorem suzukiSourceV_eq_zero_of_pow_le_allDepth
    (S : BoundingSieve) (n D z : ℕ) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp with ⟨hpSupport, hDp⟩
          have hpSupport' :
              (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
            simpa [suzukiSupportedBelow] using hpSupport
          have hpz : p < z := hpSupport'.2
          have hpow : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ 3 ≤ D := by simpa using hzD
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega : 0 < n + 1)]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
          rcases hp with ⟨⟨hpP, hpz⟩, hDp, _⟩
          have hpow : p ^ ((n + 2) + 2) < z ^ ((n + 2) + 2) :=
            Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ ((n + 2) + 2) ≤ D := by
            convert hzD using 1
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiLemma144KappaOne
/-- Equation (14.10), as a pure finite assembly theorem.  It uses only the
pointwise induction contract, nonnegativity of the outer weights, and the
nonvanishing of the normalizing Euler product.  In particular it does not
assume or prove either endpoint bound for `Σ₁₁` or `Σ₁₂`. -/
private theorem equation14_10_finset_assembly
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (T : ℕ → ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hVz : Vz ≠ 0)
    (homega : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ omega p)
    (hIH : PointwiseInductionContract support T V E β C K Δ N D σ τ) :
    sigmaOne support omega T N D σ τ ≤
      sigmaEleven support omega V Vz β N D σ τ +
        sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaOne sigmaEleven sigmaTwelve
  calc
    (∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p * T (N - 1) (D ⌈/⌉ p) p) ≤
      ∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p *
          (V p *
            (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
              C * Real.exp (Real.sqrt K) *
                E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                  (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hIH p hp) (homega p hp)
    _ = Vz *
          (∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)) +
        C * Real.exp (Real.sqrt K) * Vz *
          ∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      field_simp
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiLemma144Equation1410
/-- At `κ = 1`, the production error envelope is `Λ₀/s` at the parity sign
selected by the depth. -/
private theorem errorEnvelope_eq_lambda_div
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]
/-- Claim 14.6(i), together with the Section-13 positivity package, makes the
production error envelope antitone on the matching parity interval.  The proof
uses `E = Λ₀/s`: both `Λ₀` and `1/s` decrease on a positive interval, while
`Λ₀` is nonnegative. -/
private theorem errorEnvelope_antitoneOn_of_claim14_6
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  let sign := ErrorSign.ofDepth N
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hleft : 0 < H.betaHat + sign.epsilon := by
    rw [hH.betaHat_eq]
    linarith [hH.beta_gt_one]
  intro x hx y hy hxy
  have hx0 : 0 < x := hleft.trans_le hx.1
  have hy0 : 0 < y := hleft.trans_le hy.1
  have hlam : lambda H sign D d 0 y ≤ lambda H sign D d 0 x :=
    hi sign 0 (Or.inl rfl) hx hy hxy
  have hlamx0 : 0 ≤ lambda H sign D d 0 x :=
    lambda_nonneg H sign hD (by norm_num) hx0.le
      (hH.positive sign x hx0).le
  change errorEnvelope H N D d y ≤ errorEnvelope H N D d x
  rw [errorEnvelope_eq_lambda_div H hy0, errorEnvelope_eq_lambda_div H hx0]
  exact (div_le_div_of_nonneg_right hlam hy0.le).trans
    (div_le_div_of_nonneg_left hlamx0 hx0 hxy)
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
/-- Claim 14.6(i) makes the production error envelope antitone on the matching
parity interval. -/
private theorem errorEnvelope_antitoneOn_of_claim14_6_internal
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  exact errorEnvelope_antitoneOn_of_claim14_6 N hH hD hi
/-- Pointwise endpoint transport `E(σ) ≤ E(s)` under the Claim 14.6(i)
domain hypotheses. -/
private theorem errorEnvelope_endpoint_le_of_claim14_6
    {H : Section13HatLayers} {β D d σ s : ℝ} {N : ℕ}
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hs : s ∈ Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) :
    errorEnvelope H N D d σ ≤ errorEnvelope H N D d s := by
  have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
  exact hanti hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
/-- Restricting a support to primes below `z` does not change the middle
carrier when its upper cutoff is at most `z`. -/
private theorem sigmaOneCarrier_filter_lt_eq
    (support : Finset ℕ) {D z : ℕ} {σ τ : ℝ}
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaOneCarrier (support.filter fun p => p < z) D σ τ =
      sigmaOneCarrier support D σ τ := by
  ext p
  simp only [sigmaOneCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, hlow, hupp⟩
    exact ⟨hp, hlow, hupp⟩
  · rintro ⟨hp, hlow, hupp⟩
    refine ⟨⟨hp, ?_⟩, hlow, hupp⟩
    exact_mod_cast hupp.trans_le hvz
/-- `sigmaTwelve` is exactly unchanged when its full support is replaced by
that support cut off below `z`, provided the middle upper cutoff lies below
`z`.  This is equality, not merely monotonicity. -/
private theorem sigmaTwelve_filter_lt_eq
    (support : Finset ℕ) (omega V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (support.filter fun p => p < z) omega V E
        Vz C K Δ N D σ τ =
      sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaTwelve
  rw [sigmaOneCarrier_filter_lt_eq support hvz]
/-- Exact supported/full `sigmaTwelve` equality for a bounding sieve.  The
left support is definitionally the finite set used by `suzukiSupportedBelow`. -/
private theorem sigmaTwelve_supportedBelow_eq_full
    (S : BoundingSieve) (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (S.prodPrimes.primeFactors.filter fun p => p < z)
        S.nu V E Vz C K Δ N D σ τ =
      sigmaTwelve S.prodPrimes.primeFactors S.nu V E
        Vz C K Δ N D σ τ :=
  sigmaTwelve_filter_lt_eq S.prodPrimes.primeFactors S.nu V E
    Vz C K Δ N D z σ τ hvz
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
/-- Naturals below a positive real cutoff are exactly naturals below its natural
ceiling.  The positivity hypothesis records the power-cutoff use case. -/
private theorem nat_lt_natCeil_iff_lt_real
    {x : ℝ} {z p : ℕ} (_hx : 0 < x) (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]
/-- A positive natural base has a positive real `1/s` power cutoff, for every
real power parameter `s`. -/
private theorem natCast_rpow_one_div_pos {D : ℕ} (hD : 0 < D) (s : ℝ) :
    0 < (D : ℝ) ^ (1 / s) := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _
/-- For a base at least one, decreasing the positive power parameter increases
`D^(1/s)`. -/
private theorem rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    D ^ (1 / t) ≤ D ^ (1 / s) := by
  apply Real.rpow_le_rpow_of_exponent_le hD
  exact one_div_le_one_div_of_le hs hst
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
/-- The depth-one source layer vanishes when every natural below the strict
cutoff satisfies the cubic source bound. -/
private theorem suzukiSourceV_one_eq_zero_of_cube_lt_below
    (S : BoundingSieve) {D z : ℕ}
    (hCube : ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S 1 D z = 0 := by
  rw [suzukiSourceV_one]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpSupport, hDp⟩
  have hpz : p < z := (Finset.mem_filter.mp hpSupport).2
  exact (not_lt_of_ge hDp (hCube p hpz)).elim
/-- The exact successor recurrence after erasing the lower source cutoff.
At odd depth its upper cutoff is automatic from the strict carrier condition
on the indices actually present in the sum. -/
private theorem suzukiSourceV_succ_eq_unrestricted_strict
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddCarrier : Odd (n + 1) → ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpSupport hpNotCarrier
    have hpSupport' :
        (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
    have hpz : p < z := hpSupport'.2
    have hpPrime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      exact hpSupport'.1
    have hp0 : 0 < p := hpPrime.pos
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      exact hOddCarrier hodd p hpz
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩, hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have h := Nat.lt_of_not_ge hLowerFails
      convert h using 1
    have hDceil : D ≤ p * (D ⌈/⌉ p) :=
      (ceilDiv_le_iff_le_mul hp0).1 le_rfl
    have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hp0).2 hlt
      have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ (n + 3) := by congr 1
      rw [hpowsucc] at hmul
      omega
    rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]
/-- Case I's actual finite recurrence under the source-faithful odd condition.
The strict inequality is required only for indices `p < z`. -/
private theorem suzukiActualT_caseI_recurrence_strict
    (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
    (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D) :
    suzukiActualT S N D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
  induction N using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih ih1 =>
      cases n with
      | zero =>
          have hv := suzukiSourceV_succ_eq_unrestricted_strict
            (S := S) (n := 1) (D := D) (z := z) (by omega)
            (by simp)
          simpa [suzukiActualT] using hv
      | succ n =>
          cases n with
          | zero =>
              have hCube : ∀ p < z, p ^ 3 < D :=
                hOddCarrier (by norm_num)
              have hv1 := suzukiSourceV_one_eq_zero_of_cube_lt_below S hCube
              have hv3 := suzukiSourceV_succ_eq_unrestricted_strict
                (S := S) (n := 2) (D := D) (z := z) (by omega)
                (by intro _; exact hCube)
              simpa [suzukiActualT, hv1] using hv3
          | succ k =>
              have hOddSmall : Odd (k + 2) → ∀ p < z, p ^ 3 < D := by
                intro hk
                apply hOddCarrier
                have hk' : Odd ((k + 2) + 2) :=
                  hk.add_even (by norm_num : Even (2 : ℕ))
                convert hk' using 1
              have hrecSmall := ih (by omega : 2 ≤ k + 2) hOddSmall
              have hv := suzukiSourceV_succ_eq_unrestricted_strict
                (S := S) (n := k + 3) (D := D) (z := z) (by omega)
                (by
                  intro hk
                  apply hOddCarrier
                  convert hk using 1)
              rw [suzukiActualT_add_two, hv, hrecSmall]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro p hp
              change S.nu p * suzukiSourceV S (k + 3) (D ⌈/⌉ p) p +
                  S.nu p * suzukiActualT S (k + 1) (D ⌈/⌉ p) p =
                S.nu p * suzukiActualT S (k + 3) (D ⌈/⌉ p) p
              rw [show k + 3 = (k + 1) + 2 by omega, suzukiActualT_add_two]
              ring
/-- Equation (14.9) with the exact strict odd carrier hypothesis. -/
private theorem suzuki_equation14_9_strict
    (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
    (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D)
    {a b : ℝ} (hab : a ≤ b) :
    suzukiActualT S N D z =
      suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
        suzukiSigmaTwo S N D z b := by
  rw [suzukiActualT_caseI_recurrence_strict S hN hOddCarrier]
  unfold suzukiSigmaZero suzukiSigmaOne suzukiSigmaTwo
  let P := suzukiSupportedBelow S z
  let f : ℕ → ℝ := fun p => S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
  change (∑ p ∈ P, f p) =
    (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
      (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
        ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p
  calc
    (∑ p ∈ P, f p) =
        (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < a), f p :=
      (Finset.sum_filter_add_sum_filter_not P
        (fun p : ℕ => (p : ℝ) < a) f).symm
    _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          ((∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
            ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p) := by
      congr 1
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (P.filter (fun p : ℕ => ¬ (p : ℝ) < a))
        (fun p : ℕ => (p : ℝ) < b) f
      rw [← hsplit]
      congr 1
      · apply Finset.sum_congr
          (by ext p; simp [not_lt, and_assoc])
        intro p hp
        rfl
      · apply Finset.sum_congr
          (by
            ext p
            simp only [Finset.mem_filter, not_lt]
            constructor
            · rintro ⟨⟨hpP, hap⟩, hbp⟩
              exact ⟨hpP, hbp⟩
            · rintro ⟨hpP, hbp⟩
              exact ⟨⟨hpP, hab.trans hbp⟩, hbp⟩)
        intro p hp
        rfl
    _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
            ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
set_option maxHeartbeats 1600000
/-- In the Case-I range `D ≥ 4`, Suzuki's corrected branch is at most `2`. -/
private theorem lemma144_correctedBranch_le_two
    {D : ℕ} (hD : 4 ≤ D) :
    (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ ≤ (2 : ℝ) := by
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hmono : Real.log (4 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0)
      (by
        change (0 : ℝ) < D
        exact_mod_cast (show 0 < D by omega))
      (by exact_mod_cast hD)
  have hratio : Real.log 2 / Real.log (D : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hlogD]
    rw [hlog4] at hmono
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hden0 : 0 < 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hinv0 : 0 ≤ (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ :=
    inv_nonneg.mpr hden0.le
  have hmul := mul_le_mul_of_nonneg_right hden hinv0
  have hcancel :
      (1 - Real.log 2 / Real.log (D : ℝ)) *
          (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ = 1 := by
    exact mul_inv_cancel₀ (ne_of_gt hden0)
  rw [hcancel] at hmul
  linarith
/-- In the genuine `κ = 1`, `β = 2`, Case-I range, the literal real splitting
parameter is `s`; the corrected branch cannot dominate. -/
private theorem lemma144_realTau_eq_s_of_caseI
    {D : ℕ} {s : ℝ} (hD : 4 ≤ D) (hs : 2 ≤ s) :
    lemma144RealTau D s = s := by
  unfold lemma144RealTau
  exact max_eq_left ((lemma144_correctedBranch_le_two hD).trans hs)
/-- With the source natural ceiling, the strict upper carrier and the real
power cutoff define the same strict inequality on natural numbers. -/
private theorem lemma144_nat_lt_z_iff_lt_root
    {D z p : ℕ} {s : ℝ} (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    p < z ↔ (p : ℝ) < (D : ℝ) ^ (1 / s) := by
  apply nat_lt_natCeil_iff_lt_real
  · exact natCast_rpow_one_div_pos (by omega) s
  · exact hz
/-- Direct Case-I elimination of the actual `Σ₂`: no `lower_eq_half` input and
no estimate for `Σ₂` are used. -/
private theorem lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ}
    (hD : 4 ≤ D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSigmaTwo S N D z
      ((D : ℝ) ^ (1 / lemma144RealTau D s)) = 0 := by
  classical
  have htau : lemma144RealTau D s = s :=
    lemma144_realTau_eq_s_of_caseI hD hs
  unfold suzukiSigmaTwo
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpz : p < z := (Finset.mem_filter.mp hp'.1).2
  have hproot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (lemma144_nat_lt_z_iff_lt_root hD hz).1 hpz
  have hrootp : (D : ℝ) ^ (1 / s) ≤ (p : ℝ) := by
    simpa [htau] using hp'.2
  exact False.elim ((not_le_of_gt hproot) hrootp)
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- The real-power source bracket loses at least its linear tangent gap.
This is the weighted AM--GM (equivalently, concavity/Bernoulli) inequality. -/
private theorem rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbase0 : 0 ≤ 1 - 1 / σ := by
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ 1 - Δ by linarith) hΔ0.le hbase0 (show 0 ≤ (1 : ℝ) by norm_num)
    (show (1 - Δ) + Δ = 1 by ring)
  rw [Real.one_rpow, mul_one] at hamgm
  calc
    (1 - Δ) / σ = 1 - ((1 - Δ) * (1 - 1 / σ) + Δ * 1) := by
      field_simp [ne_of_gt hσ0]
      ring
    _ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := sub_le_sub_left hamgm 1
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- An explicit threshold beyond which the source cutoff is at least three. -/
private theorem exists_sourceSigma_three_threshold (d : ℝ) (hd : 0 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D → 3 ≤ sourceSigma D d := by
  let D0 : ℝ := Real.exp (Real.exp 3)
  have hD0 : 1 < D0 := Real.one_lt_exp_iff.mpr (Real.exp_pos 3)
  refine ⟨D0, hD0, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 3)).trans_le hD
  have hx : Real.exp 3 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hxone : 1 ≤ Real.log D := by
    have : 1 ≤ Real.exp 3 := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hpow : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hxone
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp 3 ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : 3 ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) hinner
  unfold sourceSigma
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hll)]
/-- Once `σ ≥ 3`, increasing the denominator of the exponent decreases the
power of a base at least one. -/
private theorem sourceSigma_rpow_le_cubeRoot
    {D d : ℝ} (hD : 1 ≤ D) (hσ : 3 ≤ sourceSigma D d) :
    D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) := by
  have hσpos : 0 < sourceSigma D d := lt_of_lt_of_le (by norm_num) hσ
  have hexp : 1 / sourceSigma D d ≤ 1 / (3 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hσ
  exact Real.rpow_le_rpow_of_exponent_le hD hexp
/-- Explicit eventual lower bound `2 ≤ D^(1/σ(D))`.  The assumption `1 < d`
is essential to this proof: `log D / σ(D)` then grows like a positive power of
`log D` divided by `log log D`. -/
private theorem exists_two_le_rpow_inv_sourceSigma_threshold
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      2 ≤ D ^ (1 / sourceSigma D d) := by
  let a : ℝ := (1 - 1 / d) / 2
  have hd0 : 0 < d := zero_lt_one.trans hd
  have ha : 0 < a := by
    dsimp [a]
    have hrecip := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
    have : 1 / d < 1 := by norm_num at hrecip ⊢; exact hrecip
    linarith
  let C : ℝ := max 1 (2 * Real.log 2 / a)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let X : ℝ := max 2 (max (Real.log 27) (C ^ (1 / a)))
  have hX2 : 2 ≤ X := le_max_left _ _
  have hXpos : 0 < X := by linarith
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr hXpos, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hxX : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  let x : ℝ := Real.log D
  have hx2 : 2 ≤ x := hX2.trans hxX
  have hxpos : 0 < x := by linarith
  have hlog27x : Real.log 27 ≤ x := by
    exact ((le_max_left (Real.log 27) (C ^ (1 / a))).trans
      (le_max_right 2 _)).trans hxX
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner_le : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinner_pos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hll_le : Real.log (Real.log (27 * D)) ≤ 2 * Real.log x := by
    have h := Real.strictMonoOn_log.monotoneOn hinner_pos
      (show 0 < 2 * x by positivity) hinner_le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hxpos)] at h
    have hlog2 : Real.log 2 ≤ Real.log x :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hxpos hx2
    linarith
  have hlogx : Real.log x ≤ x ^ a / a := Real.log_le_rpow_div hxpos.le ha
  have hll_bound : Real.log (Real.log (27 * D)) ≤ (2 / a) * x ^ a := by
    calc
      _ ≤ 2 * Real.log x := hll_le
      _ ≤ 2 * (x ^ a / a) := mul_le_mul_of_nonneg_left hlogx (by norm_num)
      _ = (2 / a) * x ^ a := by ring
  have hCroot : C ^ (1 / a) ≤ x := by
    exact ((le_max_right (Real.log 27) (C ^ (1 / a))).trans
      (le_max_right 2 _)).trans hxX
  have hCa : C ≤ x ^ a := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hCpos.le _) hCroot ha.le
    have hp : (C ^ (1 / a)) ^ a = C := by
      rw [← Real.rpow_mul hCpos.le]
      have : (1 / a) * a = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hp] at hr
  have htargeta : 2 * Real.log 2 / a ≤ x ^ a :=
    (le_max_right (1 : ℝ) _).trans hCa
  have hllpos : 0 < Real.log (Real.log (27 * D)) := by
    apply Real.log_pos
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hsigpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hxpos _) hllpos
  have hexponents : 1 / d + a + a = 1 := by
    dsimp [a]
    ring
  have hlog2sigma : Real.log 2 * sourceSigma D d ≤ x := by
    unfold sourceSigma
    have hnonneg : 0 ≤ Real.log 2 * x ^ (1 / d) := by positivity
    calc
      Real.log 2 * (x ^ (1 / d) * Real.log (Real.log (27 * D))) ≤
          Real.log 2 * (x ^ (1 / d) * ((2 / a) * x ^ a)) := by
            gcongr
      _ = (2 * Real.log 2 / a) * (x ^ (1 / d) * x ^ a) := by ring
      _ ≤ x ^ a * (x ^ (1 / d) * x ^ a) := by gcongr
      _ = x := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        have he : a + (1 / d + a) = 1 := by linarith [hexponents]
        rw [he, Real.rpow_one]
  have hquot : Real.log 2 ≤ Real.log D / sourceSigma D d := by
    rw [le_div_iff₀ hsigpos]
    simpa [x, mul_comm] using hlog2sigma
  rw [Real.rpow_def_of_pos hDpos]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using hquot)
/-- The three moving geometric size premises share one explicit threshold. -/
private theorem exists_sourceSigma_geometry_threshold (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      3 ≤ sourceSigma D d ∧
      D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) ∧
      2 ≤ D ^ (1 / sourceSigma D d) := by
  obtain ⟨D3, hD3, hthree⟩ := exists_sourceSigma_three_threshold d (zero_lt_one.trans hd)
  obtain ⟨D2, hD2, htwo⟩ := exists_two_le_rpow_inv_sourceSigma_threshold d hd
  let D0 := max D3 D2
  refine ⟨D0, hD3.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have h3D : D3 ≤ D := (le_max_left _ _).trans hD
  have h2D : D2 ≤ D := (le_max_right _ _).trans hD
  have hDone : 1 ≤ D := (le_of_lt hD3).trans h3D
  exact ⟨hthree D h3D, sourceSigma_rpow_le_cubeRoot hDone (hthree D h3D), htwo D h2D⟩
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
private theorem inheritedCoordinate_gt_one_of_lt_sqrt
    {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ))) :
    1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log
    (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (2 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have : (2 : ℝ) < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    norm_num [one_div] at hloglt ⊢
    nlinarith
  linarith
/-- Every actual recurrence index at the even endpoint has inherited
coordinate strictly inside the predecessor's open odd parity domain.  This is
the strict inequality which the formal endpoint `2 - 1 = 1` itself lacks. -/
private theorem lemma144_caseI_even_endpoint_inherited_domain
    (S : BoundingSieve) {M D z : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
    ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
  have hcoord : 1 < inheritedCoordinate D p :=
    inheritedCoordinate_gt_one_of_lt_sqrt hpPrime.two_le (by omega) hpRoot
  have hMmod : M % 2 = 0 := Nat.even_iff.mp hM
  have hpredOdd : (M - 1) % 2 = 1 := by omega
  simp only [KappaOneModel.parityDomain, hpredOdd, if_pos, Set.mem_Ioi]
  norm_num
  exact hcoord
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Finset Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- A single cutoff depending only on `d` gives all geometry preceding the
strict Section-13 threshold, uniformly in `N` and in every Case-I coordinate
`2 ≤ s ≤ sourceSigma D d`. -/
private theorem exists_caseI_preThreshold_geometry_packet
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧
      ∀ (D _N : ℕ), D0 ≤ (D : ℝ) →
      ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
        CaseIPreThresholdGeometryPacket D d s := by
  obtain ⟨Dσ, hDσ, hσ⟩ :=
    exists_sourceSigma_geometry_threshold d hd
  let D0 : ℝ := max Dσ 4
  refine ⟨D0, hDσ.trans_le (le_max_left _ _), ?_⟩
  intro D N hD s hs hsσ
  have hDσD : Dσ ≤ (D : ℝ) := (le_max_left Dσ 4).trans hD
  have hD4R : (4 : ℝ) ≤ (D : ℝ) := (le_max_right Dσ 4).trans hD
  have hD4 : 4 ≤ D := by exact_mod_cast hD4R
  obtain ⟨hσ3aux, _hroot, hpowσaux⟩ := hσ (D : ℝ) hDσD
  have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := by
    simpa [sourceSigma] using hσ3aux
  have hpowσ : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) := by
    simpa [sourceSigma] using hpowσaux
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have horder := rpow_one_div_mono_of_le hD1 hs0 hsσ
  exact {
    hD4 := hD4
    hsigma := (by linarith : 1 < sourceSigma (D : ℝ) d)
    hpowerSigma := hpowσ
    hpowerS := hpowσ.trans horder
    hpowerOrder := horder }
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BridgeAssembly
open Section10CanonicalXi
private lemma xi_sub_two_log_antitone_exp_two :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici (Real.exp 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 2))
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt ((Real.exp_pos 2).trans_le hs))).const_mul 2
      |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := (Real.exp_pos 2).trans hs
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hs
    exact ((xi_hasDerivAt hs1).differentiableAt.sub
      ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : Real.exp 2 ≤ s := hs.le
    have hspos : 0 < s := (Real.exp_pos 2).trans_le hs'
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs'
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      simpa only [Pi.sub_def, xi_deriv hs1, div_eq_mul_inv] using
        ((xi_hasDerivAt hs1).sub
          ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2)).deriv
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')
private lemma xi_le_two_log_add_exp_two {s : ℝ} (hs : Real.exp 2 ≤ s) :
    xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone_exp_two
    (show Real.exp 2 ∈ Ici (Real.exp 2) by simp)
    (show s ∈ Ici (Real.exp 2) from hs) hs
  dsimp at h
  rw [Real.log_exp] at h
  linarith
/-- The canonical phase in the increasing-envelope edge is at most a fixed
multiple of `log (e s)`. -/
private lemma canonicalXi_add_const_le_log_e_mul (c : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, Real.exp 2 ≤ s →
      xi s + c - 2 / s ≤ A * Real.log (Real.exp 1 * s) := by
  let A : ℝ := 2 + |xi (Real.exp 2) + c|
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (xi (Real.exp 2) + c)]
  refine ⟨A, hA, ?_⟩
  intro s hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hs1 : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hxi : xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
    exact xi_le_two_log_add_exp_two hs
  have habs : xi (Real.exp 2) + c ≤ |xi (Real.exp 2) + c| := le_abs_self _
  have hlogeq : Real.log (Real.exp 1 * s) = 1 + Real.log s := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  rw [hlogeq]
  dsimp [A]
  have hdiv : 0 ≤ 2 / s := div_nonneg (by norm_num) hspos.le
  nlinarith [abs_nonneg (xi (Real.exp 2) + c)]
/-- Lemma 10.28's increasing envelope gives the missing direction of Lemma
10.29, uniformly after one fixed cutoff. -/
private theorem section10_reverse_unitShift_after_cutoff
    {R : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < R s)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge R) :
    ∃ A S : ℝ, 1 ≤ A ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
      R (s - 1) ≤ A * (s * Real.log (Real.exp 1 * s)) * R s := by
  rcases hedge with ⟨c, S, hc, hS, hS4, hedge⟩
  obtain ⟨A, hA, hxi⟩ := canonicalXi_add_const_le_log_e_mul c
  refine ⟨A, S, hA, hS, hS4, ?_⟩
  intro s hs
  have hsphase := hS.trans hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hsphase
  have hRs : 0 ≤ R s := (hpos s hspos).le
  have hcoeff := hxi s hsphase
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff hspos.le) hRs
  have henv := hedge s hs
  nlinarith
private lemma reverseRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (proposition131iiiReverseRatio H sign) (Icc 2 S) := by
  intro s hs
  have hspos : 0 < s := by linarith [hs.1]
  have hsmpos : 0 < s - 1 := by linarith [hs.1]
  have hnumAt : ContinuousAt (H.T sign.opposite) (s - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds hsmpos)
  have hnum : ContinuousAt (fun t : ℝ => H.T sign.opposite (t - 1)) s :=
    hnumAt.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hden : ContinuousAt (H.T sign) s :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds hspos)
  exact (hnum.div hden (ne_of_gt (hH.positive sign s hspos))).continuousWithinAt
private theorem reverseRatio_compact_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ s, s ∈ Icc (2 : ℝ) S →
      proposition131iiiReverseRatio H sign s ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (reverseRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun s hs => hB _ ⟨s, hs, rfl⟩⟩
/-- Source-faithful uniform reverse adjacent ratio.  A single constant works for
both signs and every moving endpoint `2 ≤ s ≤ σ`.  The only residual source
premise is the increasing-envelope half of Lemma 10.28 for the common `Qhat`;
compact coordinates are discharged by continuity and positivity. -/
private theorem proposition131iii_uniform_reverse_adjacent_ratio
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  obtain ⟨A, S, hA, hS, hS4, hshift⟩ :=
    section10_reverse_unitShift_after_cutoff
      (fun s hs => section13Qhat_pos hH.toSection13HatContract hs) hedge
  obtain ⟨Bp, hBp⟩ := reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.minus S
  let K : ℝ := (section13_bridgeAtThree hH ErrorSign.plus).K
  let Ctail : ℝ := K ^ 2 * A
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hK1 : 1 ≤ K := (section13_bridgeAtThree hH ErrorSign.plus).one_le_K
  have hCtail1 : 1 ≤ Ctail := by
    dsimp [Ctail]
    nlinarith [sq_nonneg K]
  have hC1 : 1 ≤ C := hCtail1.trans (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  intro sign s σ hs hsσ
  have hspos : 0 < s := by linarith
  have hσpos : 0 < σ := hspos.trans_le hsσ
  have hlogs : 0 < Real.log (Real.exp 1 * s) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
    have : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
    have : 0 ≤ Real.log σ := Real.log_nonneg (by linarith)
    linarith
  have hlogmono : Real.log (Real.exp 1 * s) ≤ Real.log (Real.exp 1 * σ) :=
    Real.log_le_log (mul_pos (Real.exp_pos 1) hspos)
      (mul_le_mul_of_nonneg_left hsσ (Real.exp_pos 1).le)
  have hprodmono : s * Real.log (Real.exp 1 * s) ≤
      σ * Real.log (Real.exp 1 * σ) :=
    mul_le_mul hsσ hlogmono hlogs.le hσpos.le
  by_cases htail : S ≤ s
  · let B := section13_bridgeAtThree hH sign
    let Bopp := section13_bridgeAtThree hH sign.opposite
    have hs4 : 4 ≤ s := hS4.trans htail
    have hs3 : 3 ≤ s := by linarith
    have hsm3 : 3 ≤ s - 1 := by linarith
    have hQshift := hshift s htail
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    have hfactor0 : 0 ≤ A * (s * Real.log (Real.exp 1 * s)) :=
      mul_nonneg hA0 (mul_nonneg hspos.le hlogs.le)
    have hraw : H.T sign.opposite (s - 1) ≤
        Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
      calc
        H.T sign.opposite (s - 1) ≤ Bopp.K * Bopp.Qhat (s - 1) := Bopp.hat_le (s - 1) hsm3
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) * B.Qhat s) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans Bopp.one_le_K)
          change section13Qhat H (s - 1) ≤
            A * (s * Real.log (Real.exp 1 * s)) * section13Qhat H s
          exact hQshift
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left (B.Q_le s hs3) hfactor0
          · exact zero_le_one.trans Bopp.one_le_K
        _ = Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
          change Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) = K ^ 2 * A *
              (s * Real.log (Real.exp 1 * s)) * H.T sign s
          have hKB : B.K = K := by cases sign <;> rfl
          have hKBopp : Bopp.K = K := by cases sign <;> rfl
          rw [hKB, hKBopp]
          ring
    have hTpos : 0 < H.T sign s := hH.positive sign s hspos
    apply (div_le_iff₀ hTpos).2
    calc
      H.T sign.opposite (s - 1) ≤
          Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := hraw
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) * H.T sign s := by
        apply mul_le_mul_of_nonneg_right _ hTpos.le
        exact mul_le_mul (le_max_left _ _) hprodmono
          (mul_nonneg hspos.le hlogs.le) (by positivity)
  · have hsS : s ≤ S := (lt_of_not_ge htail).le
    have hlocal : proposition131iiiReverseRatio H sign s ≤ Ccompact := by
      cases sign with
      | plus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.plus s ≤ Bp := hBp s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_left _ _
            _ ≤ Ccompact := le_max_right _ _
      | minus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.minus s ≤ Bm := hBm s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_right _ _
            _ ≤ Ccompact := le_max_right _ _
    have hσfactor : 1 ≤ σ * Real.log (Real.exp 1 * σ) := by
      have hlogge : 1 ≤ Real.log (Real.exp 1 * σ) := by
        rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
        exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
      nlinarith
    calc
      proposition131iiiReverseRatio H sign s ≤ Ccompact := hlocal
      _ ≤ Ccompact * (σ * Real.log (Real.exp 1 * σ)) := by
        exact le_mul_of_one_le_right (by dsimp [Ccompact]; positivity) hσfactor
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 2400000
open BridgeAssembly
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
open Section10Equation1053NonCircular
open Section10Equation1055SourceExpansion
/-- The normalized plus slope for `Qhat` is bounded below on the fixed initial
interval used by the first-crossing argument. -/
private lemma section13Qhat_normalizedPlusSlope_bddBelow
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ B : ℝ, ∀ u ∈ Icc (3 : ℝ) (Real.exp 2 + 1),
      -normalizedMinusBase (section13Qhat H) xi u ≤ B := by
  let f : ℝ → ℝ := fun u => -normalizedMinusBase (section13Qhat H) xi u
  have hf : ContinuousOn f (Icc (3 : ℝ) (Real.exp 2 + 1)) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hum0 : 0 < u - 1 := by linarith [hu.1]
    have hQu : 0 < section13Qhat H u :=
      section13Qhat_pos hH.toSection13HatContract hu0
    have hQc : ContinuousAt (section13Qhat H) u :=
      (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hu0)
    have hQmc : ContinuousAt (fun v : ℝ => section13Qhat H (v - 1)) u :=
      ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hum0)).comp_of_eq
          (continuousAt_id.sub continuousAt_const) (by simp)
    have hbase : ContinuousAt (normalizedMinusBase (section13Qhat H) xi) u := by
      exact (((hQmc.neg.div (continuousAt_id.mul hQc)
        (mul_ne_zero (ne_of_gt hu0) (ne_of_gt hQu))).add
          xi_continuous.continuousAt).sub
            (continuousAt_const.div continuousAt_id (ne_of_gt hu0)))
    exact hbase.neg.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨B, ?_⟩
  intro u hu
  exact hB ⟨u, hu, rfl⟩
/-- Lemma 10.28, increasing-envelope half, for the canonical Section-13
solution `Qhat`.  The proof uses the genuine first crossing and the internal
(10.53)/(10.55) integration-by-parts estimate; neither a derivative sign nor a
unit-shift ratio is assumed. -/
private theorem section13Qhat_reverseEnvelopeEdge
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H) := by
  let h : FirstCrossingDDEApparatus (section13Qhat H) 3 :=
    { adjoint := section13AdjointPlus
      beta_ge_one := by norm_num
      continuous := (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
        intro s hs
        norm_num at hs ⊢
        linarith)
      positive := by
        intro s hs
        exact section13Qhat_pos hH.toSection13HatContract (by linarith)
      original_dde := by
        intro s hs
        exact section13Qhat_dde hH.toSection13HatContract hs
      adjoint_positive := by
        intro s hs
        dsimp [section13AdjointPlus]
        nlinarith [sq_nonneg (s - 1)]
      adjoint_dde := by
        intro s _hs
        exact section13AdjointPlus_dde s
      pairing_zero := by
        intro s hs
        have hz := section13Qhat_pairing_zero hH hs
        have heq := sub_eq_zero.mp hz
        simpa [section10SignedPairing, section13AdjointPlus] using heq }
  have hadj : h.adjoint = explicitKappaOneAdjointPlus := by
    funext s
    rfl
  let M := section10_plus_commonMajorant_internal h hadj (by norm_num)
    (le_rfl : Real.exp 2 + 1 ≤ Real.exp 2 + 1)
    (section13Qhat_normalizedPlusSlope_bddBelow hH)
  refine ⟨M.cPlus, M.cutoff, M.one_le_cPlus, ?_, M.four_le_cutoff, M.envelope_slope_nonneg⟩
  have : Real.exp 2 + 1 ≤ M.cutoff := by
    dsimp [M]
    exact le_rfl
  linarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 2400000
/-- Proposition 13.1(iii), reverse adjacent-ratio direction, with the residual
Lemma-10.28 envelope premise discharged internally from the Section-13 source
contract.  One constant works for both signs and all `2 ≤ s ≤ σ`. -/
private theorem proposition131iii_uniform_reverse_adjacent_ratio_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  exact proposition131iii_uniform_reverse_adjacent_ratio hH
    (section13Qhat_reverseEnvelopeEdge hH)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000
/-- The source contraction has a canonical strict midpoint enlargement. -/
private theorem exists_sigma12_sameC_strictFactor
    {σ Δ : ℝ} (hσ : 1 < σ) (hΔ : Δ < 1) :
    ∃ q : Lemma144StrictFactor,
      q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
      sigma12ContractionMultiplier σ Δ < q.ρ := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbasepos : 0 < 1 - 1 / σ := sub_pos.mpr ((div_lt_one hσ0).2 hσ)
  have hbaselt : 1 - 1 / σ < 1 := by
    have : 0 < 1 / σ := one_div_pos.mpr hσ0
    linarith
  have hexp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have ha0 : 0 ≤ sigma12ContractionMultiplier σ Δ := by
    exact Real.rpow_nonneg hbasepos.le _
  have ha1 : sigma12ContractionMultiplier σ Δ < 1 := by
    exact Real.rpow_lt_one hbasepos.le hbaselt hexp
  let q : Lemma144StrictFactor :=
    { ρ := (1 + sigma12ContractionMultiplier σ Δ) / 2
      nonneg := by linarith
      lt_one := by linarith }
  refine ⟨q, rfl, ?_⟩
  dsimp [q]
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Bernoulli/weighted-AM--GM lower bound for the Claim-14.6 contraction gap. -/
private theorem caseI_rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  exact MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.rpow_contraction_gap
    hΔ0 hΔ1 hσ
/-- The canonical midpoint strict factor leaves at least half of the elementary
Claim-14.6 gap. -/
private theorem caseI_midpoint_gap_lower
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    ∃ q : Lemma144StrictFactor,
      q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
      (1 - Δ) / (2 * σ) ≤ 1 - q.ρ := by
  obtain ⟨q, hq, _⟩ := exists_sigma12_sameC_strictFactor hσ hΔ1
  refine ⟨q, hq, ?_⟩
  have hgap := caseI_rpow_contraction_gap hΔ0 hΔ1 hσ
  rw [hq]
  unfold sigma12ContractionMultiplier
  calc
    (1 - Δ) / (2 * σ) = ((1 - Δ) / σ) / 2 := by ring
    _ ≤ (1 - (1 - 1 / σ) ^ (1 - Δ)) / 2 :=
      div_le_div_of_nonneg_right hgap (by norm_num)
    _ = 1 - (1 + (1 - 1 / σ) ^ (1 - Δ)) / 2 := by ring
/-- Every fixed source-order side coefficient is eventually absorbed by the
same-`C` midpoint gap.  This is the complete scalar step in (14.23); its proof
uses the literal `sourceSigma` and the growth of `log (log D)`. -/
private theorem eventually_caseISourceOrderCoefficient_le_sameC_gap
    {A d Δ : ℝ} (_hA : 0 ≤ A) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) :
    ∀ᶠ D : ℝ in atTop,
      ∃ q : Lemma144StrictFactor,
        q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
        caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
  have hβ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hd0 : 0 < d := by
    have : 0 < 7 / (1 - Δ) := by positivity
    linarith
  have hloglog : Tendsto (fun D : ℝ => Real.log (Real.log D)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let L : ℝ := max 1 (2 * A / (1 - Δ))
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      hloglog.eventually_ge_atTop L] with D hD hll
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 1)).trans_le hD
  have hlogDlower : Real.exp 1 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hlogD1 : 1 ≤ Real.log D :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hlogDlower
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp 1 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinnerpos : 0 < Real.log (27 * D) := (Real.exp_pos 1).trans hinner
  have hll27 : 1 < Real.log (Real.log (27 * D)) := by
    exact (Real.lt_log_iff_exp_lt hinnerpos).2 hinner
  have hfirst : 1 ≤ (Real.log D) ^ (1 / d) :=
    Real.one_le_rpow hlogD1 (one_div_nonneg.mpr hd0.le)
  have hσ : 1 < sourceSigma D d := by
    rw [sourceSigma]
    have hfirst0 : 0 < (Real.log D) ^ (1 / d) := by positivity
    calc
      1 ≤ (Real.log D) ^ (1 / d) := hfirst
      _ < (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hll27 hfirst0
  obtain ⟨q, hq, hqgap⟩ := caseI_midpoint_gap_lower hΔ0 hΔ1 hσ
  refine ⟨q, hq, ?_⟩
  have hll1 : 1 ≤ Real.log (Real.log D) := (le_max_left 1 _).trans hll
  have hllpos : 0 < Real.log (Real.log D) := zero_lt_one.trans_le hll1
  have hσpos : 0 < sourceSigma D d := zero_lt_one.trans hσ
  have hL : 2 * A / (1 - Δ) ≤ Real.log (Real.log D) :=
    (le_max_right 1 _).trans hll
  have hAover : A / Real.log (Real.log D) ≤ (1 - Δ) / 2 := by
    rw [div_le_iff₀ hllpos]
    have := mul_le_mul_of_nonneg_right hL (show 0 ≤ (1 - Δ) / 2 by positivity)
    field_simp [ne_of_gt hβ] at this ⊢
    nlinarith
  unfold caseISourceOrderCoefficient
  have hdivide := div_le_div_of_nonneg_right hAover hσpos.le
  calc
    A / (Real.log (Real.log D) * sourceSigma D d) =
        (A / Real.log (Real.log D)) / sourceSigma D d := by ring
    _ ≤ ((1 - Δ) / 2) / sourceSigma D d := hdivide
    _ = (1 - Δ) / (2 * sourceSigma D d) := by ring
    _ ≤ 1 - q.ρ := hqgap
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
/-- The Euler product decreases when its cutoff increases. -/
private theorem suzukiVProduct_mono_antitone
    (S : BoundingSieve) {x y : ℝ} (hxy : x ≤ y) :
    suzukiVProduct S y ≤ suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  simp only [Finset.prod_filter]
  apply Finset.prod_le_prod
  · intro p hp
    split_ifs
    · have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
    · norm_num
  · intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
    by_cases hpy : (p : ℝ) < y
    · by_cases hpx : (p : ℝ) < x
      · simp [hpy, hpx]
      · simp [hpy, hpx]
        exact (S.nu_pos_of_prime p hpprime hpdiv).le
    · have hnpx : ¬ (p : ℝ) < x := fun hpx => hpy (hpx.trans_le hxy)
      simp [hpy, hnpx]
/-- The direct Claim-14.5 packet already has (indeed, is smaller than) the
required `1/(loglog D * σ)` source order.  This is the complete `Σ₀`
normalisation; its hypotheses are only positivity/range data. -/
private theorem caseISigmaZeroDirectRemainder_le_sourceOrder
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D z : ℕ} {C C145 K d Δ : ℝ}
    (hD : 1 < (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hlllog : Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ))
    (hzD : (z : ℝ) ≤ (D : ℝ))
    (hσ : 0 < sourceSigma (D : ℝ) d)
    (hC : 0 < C) (hC145 : 0 ≤ C145)
    (hE : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) :
    caseISigmaZeroDirectRemainder S H N D C145 K d Δ ≤
      caseISourceOrderCoefficient (C145 / C) (D : ℝ) d *
        sigma12InheritedBudget S H N D z C K d Δ
          (sourceSigma (D : ℝ) d) := by
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hV := suzukiVProduct_mono_antitone S hzD
  have hexp : 0 ≤ Real.exp (Real.sqrt K) := (Real.exp_pos _).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hVz : 0 ≤ suzukiVProduct S (z : ℝ) := (suzukiVProduct_pos S _).le
  unfold caseISigmaZeroDirectRemainder claim14_5Scale
    caseISourceOrderCoefficient sigma12InheritedBudget
  have hfront :
      C145 * suzukiVProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
          (Real.log (D : ℝ)) ^ (-Δ) ≤
        C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
          (Real.log (D : ℝ)) ^ (-Δ) := by gcongr
  have hden :
      1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
        1 / (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_right hlllog hσ.le
  calc
    C145 * (suzukiVProduct S (D : ℝ) *
        (Real.exp (Real.sqrt K) /
          (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) =
      (C145 * suzukiVProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) := by ring
    _ ≤ (C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) := by
          gcongr
    _ ≤ (C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d)) := by
          apply mul_le_mul_of_nonneg_left hden
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC145 hVz) hexp) hE) hL
    _ = (C145 / C /
          (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d)) *
        (C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
          (Real.log (D : ℝ)) ^ (-Δ) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) := by
          field_simp [ne_of_gt hC]
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- Pointwise normalization of the Claim-14.5 endpoint into the budget at `s`.
The Claim-14.6 transport is supplied at this same `D`; no new eventual cutoff
is selected here. This applies to both the strict Case-I range and `s = 2`. -/
private theorem caseI_claim145Scale_le_transported_remainderUnit
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {C CB K d Δ s : ℝ}
    (hH : Section13HatSourceContract H) (hD3 : 3 ≤ D)
    (hC : 0 < C) (hCB : 0 ≤ CB) (hs : 1 ≤ s)
    (hsσ : s ≤ sourceSigma (D : ℝ) d)
    (htransport : errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) ≤
      errorEnvelope H N (D : ℝ) d s) :
    CB * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
        (D : ℝ) (sourceSigma (D : ℝ) d) := by
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog := Real.log_pos hD
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    apply (Real.lt_log_iff_exp_lt (zero_lt_one.trans hD)).2
    exact (show Real.exp 1 < 3 by linarith [Real.exp_one_lt_d9]).trans_le
      (by exact_mod_cast hD3)
  have hσ : 0 < sourceSigma (D : ℝ) d := zero_lt_one.trans_le (hs.trans hsσ)
  have hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ) := by
    have hroot : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hD.le
          ((div_le_one (zero_lt_one.trans_le hs)).2 hs)
    exact_mod_cast (Nat.ceil_le.mpr hroot)
  have hsource := caseISigmaZeroDirectRemainder_le_sourceOrder S H
    (N := N) (C := C) (C145 := CB) (K := K) (Δ := Δ)
    hD hll (by linarith [Real.log_le_sub_one_of_pos hlog]) hzD hσ hC hCB
    (errorEnvelope_nonneg H N hD hσ.le (hH.positive _ _ hσ).le)
  have hbudget :
      sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ
          (sourceSigma (D : ℝ) d) ≤
        sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s := by
    unfold sigma12InheritedBudget
    have hV := suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)
    exact mul_le_mul_of_nonneg_left htransport (by positivity)
  have hcoef : 0 ≤ caseISourceOrderCoefficient (CB / C) (D : ℝ) d := by
    unfold caseISourceOrderCoefficient
    exact div_nonneg (div_nonneg hCB hC.le) (mul_nonneg hll.le hσ.le)
  exact hsource.trans (by
    convert mul_le_mul_of_nonneg_left hbudget hcoef using 1
    simp only [caseISourceOrderCoefficient, caseI1423RemainderUnit]
    ring)
/-- Add the three independently paid endpoint terms and spend their combined
source-order coefficient against the remaining contraction budget. -/
private theorem caseI_three_remainders_le_gap
    {x₀ x₁ x₂ a₀ a₁ a₂ B D d ρ : ℝ} (hB : 0 ≤ B)
    (h₀ : x₀ ≤ a₀ * caseI1423RemainderUnit B D (sourceSigma D d))
    (h₁ : x₁ ≤ a₁ * caseI1423RemainderUnit B D (sourceSigma D d))
    (h₂ : x₂ ≤ a₂ * caseI1423RemainderUnit B D (sourceSigma D d))
    (hgap : caseISourceOrderCoefficient (a₀ + a₁ + a₂) D d ≤ 1 - ρ) :
    x₀ + x₁ + x₂ ≤ (1 - ρ) * B := by
  calc
    x₀ + x₁ + x₂ ≤ (a₀ + a₁ + a₂) *
        caseI1423RemainderUnit B D (sourceSigma D d) := by linarith
    _ = caseISourceOrderCoefficient (a₀ + a₁ + a₂) D d * B := by
      unfold caseI1423RemainderUnit caseISourceOrderCoefficient
      ring
    _ ≤ (1 - ρ) * B := mul_le_mul_of_nonneg_right hgap hB
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option autoImplicit false
set_option maxHeartbeats 1600000
/-- Quantitative source-large replacement for
`eventually_caseISourceOrderCoefficient_le_sameC_gap`.
The witness `C1min` is selected before `C1,K,D,A`. -/
private theorem exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
    {Amax d Δ Θ : ℝ}
    (hAmax : 0 ≤ Amax) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hΘ : 0 < Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D A : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        0 ≤ A → A ≤ Amax → C1 * K ^ Θ < Real.log D →
        ∃ q : Lemma144StrictFactor,
          q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
          caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
  have hev := eventually_caseISourceOrderCoefficient_le_sameC_gap
    hAmax hΔ0 hΔ1 hd
  obtain ⟨Dpre, hpre⟩ := eventually_atTop.1 hev
  let Dcut : ℝ := max Dpre (Real.exp (Real.exp 1))
  let C1min : ℝ := max 1 (Real.log Dcut)
  have hDcut0 : 0 < Dcut :=
    (Real.exp_pos (Real.exp 1)).trans_le (le_max_right _ _)
  have hC1min1 : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, hC1min1, ?_⟩
  intro C1 K D A hC1 hK hD2 hA hAAmax hlarge
  have hK0 : 0 < K := by linarith
  have hKpow1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hΘ.le
  have hC11 : 1 ≤ C1 := hC1min1.trans hC1
  have hbudget : C1min ≤ C1 * K ^ Θ := by
    calc
      C1min ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow1 (by linarith)
  have hlogcut : Real.log Dcut < Real.log D :=
    (le_max_right 1 (Real.log Dcut)).trans_lt (hbudget.trans_lt hlarge)
  have hD0 : 0 < D := by linarith
  have hcutD : Dcut < D := by
    have he := Real.exp_lt_exp.mpr hlogcut
    rw [Real.exp_log hDcut0, Real.exp_log hD0] at he
    exact he
  obtain ⟨q, hq, hcoefMax⟩ :=
    hpre D ((le_max_left Dpre (Real.exp (Real.exp 1))).trans hcutD.le)
  have hlogD_exp : Real.exp 1 < Real.log D := by
    have hcutExp : Real.exp (Real.exp 1) ≤ Dcut := le_max_right _ _
    have hExpD : Real.exp (Real.exp 1) < D := hcutExp.trans_lt hcutD
    exact (Real.lt_log_iff_exp_lt hD0).2 hExpD
  have hll : 0 < Real.log (Real.log D) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlogD_exp)
  have hd0 : 0 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
    linarith
  have hlog27 : 1 < Real.log (27 * D) := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)).2
    nlinarith [Real.exp_one_lt_d9]
  have hsigma : 0 < sourceSigma D d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
      (Real.log_pos hlog27)
  have hden : 0 < Real.log (Real.log D) * sourceSigma D d := mul_pos hll hsigma
  refine ⟨q, hq, ?_⟩
  unfold caseISourceOrderCoefficient at hcoefMax ⊢
  calc
    A / (Real.log (Real.log D) * sourceSigma D d) ≤
        Amax / (Real.log (Real.log D) * sourceSigma D d) :=
      (div_le_div_iff_of_pos_right hden).2 hAAmax
    _ ≤ 1 - q.ρ := hcoefMax
/-- Under the common scale `C ≥ A*C145`, the direct `Σ₀` coefficient is
bounded before `C145` and `C` are chosen. -/
private theorem caseISigmaZero_ratio_le_commonScale
    {A C C145 : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hscale : A * C145 ≤ C) :
    C145 / C ≤ 1 / A := by
  rw [div_le_div_iff₀ hC hA]
  nlinarith
/-- The three endpoint constants have a fixed upper bound under the common
scale `C ≥ max 3 (A*C145)`.  This is the `Amax` supplied to the quantitative
source-order theorem above. -/
private theorem caseI_endpointCoefficient_le_commonScale
    {A C C145 K L R : ℝ}
    (hA : 0 < A) (hC3 : 3 ≤ C) (hscale : A * C145 ≤ C)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    C145 / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R ≤
      1 / A + 2 * L * R + 12 * R := by
  have hC : 0 < C := by linarith
  have hzero := caseISigmaZero_ratio_le_commonScale hA hC hscale
  have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
  have hden : 0 < C * Real.exp (Real.sqrt K) := mul_pos hC (Real.exp_pos _)
  have hden3 : 3 ≤ C * Real.exp (Real.sqrt K) := by nlinarith
  have hmid : 6 * L * R / (C * Real.exp (Real.sqrt K)) ≤ 2 * L * R := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hL hR]
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
private theorem evenEndpoint_carrier_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ : ℝ}
    (_hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ 2 := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) := hp'.2.2
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  by_cases hminp : Dmin ≤ p
  · calc
      Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
      _ = p ^ 2 := by ring
      _ ≤ D := Nat.le_of_lt hsquare
  · have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
    calc
      Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
      _ = Dmin ^ 2 := by ring
      _ ≤ D := hD
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
namespace SuzukiClaim145SourceParameters
variable {d Δ Θ : ℝ}
private theorem d_pos (h : SuzukiClaim145SourceParameters d Δ Θ) : 0 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr h.hDelta_lt
  exact (div_pos (by norm_num) hden).trans h.h14_1
private theorem two_lt_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hfrac : 2 / Θ < 1 := by linarith [h.h14_4, h.hDelta_pos]
  simpa only [one_mul] using (div_lt_iff₀ h.hTheta_pos).mp hfrac
private theorem one_le_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 1 ≤ Θ :=
  h.two_lt_theta.le.trans' (by norm_num)
end SuzukiClaim145SourceParameters
end MathlibNt.SieveTheory
end

section
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 2000000
/-- Under the source parameter packet, the literal Case-I `(14.23)` scalar has
one cutoff in the separator `C1`, chosen before arbitrary `K` and `D`. -/
private theorem exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log D →
        K ^ 2 * sourceSigma D d ^ 3 *
            Real.log (Real.exp 1 * sourceSigma D d) *
            Real.log (Real.log D) /
            (Real.log D) ^ (1 - Δ) ≤ 1 := by
  let η : ℝ := 1 - Δ - (2 / Θ + 3 / d)
  have hη : 0 < η := by
    dsimp [η]
    linarith [hsrc.h14_4]
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hd : 0 < d := hsrc.d_pos
  have hΘ : 0 < Θ := hsrc.hTheta_pos
  have hinvd : 1 / d ≤ 1 := by
    have hd7 : 7 < d := by
      have hβ : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
      have hβlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
      have hquot : 7 < 7 / (1 - Δ) := by
        apply (lt_div_iff₀ hβ).2
        nlinarith
      exact hquot.trans hsrc.h14_1
    have hd1 : 1 < d := by linarith
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd1
    norm_num at h ⊢
    exact h.le
  have hdom0 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) hδ).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
  let C1min : ℝ := max (max (Real.exp 1) (max (Real.log 27) 2)) Xlog
  have hC1min : 1 ≤ C1min := by
    exact (Real.one_le_exp (by norm_num)).trans
      ((le_max_left (Real.exp 1) (max (Real.log 27) 2)).trans
        (le_max_left _ _))
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 K D hC1 hK hD2 hlarge
  let x : ℝ := Real.log D
  let q : ℝ := Real.log x
  let ell : ℝ := Real.log (Real.log (27 * D))
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
  have hxC1 : C1 < x := by
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hC1min.trans hC1))
      _ < x := by simpa [x] using hlarge
  have hxMin : C1min < x := hC1.trans_lt hxC1
  have hxe : Real.exp 1 < x :=
    ((le_max_left (Real.exp 1) (max (Real.log 27) 2)).trans
      (le_max_left _ _)).trans_lt hxMin
  have hx27 : Real.log 27 ≤ x :=
    ((le_max_left (Real.log 27) 2).trans
      ((le_max_right (Real.exp 1) _).trans (le_max_left _ _))).trans hxMin.le
  have hx2 : 2 ≤ x :=
    ((le_max_right (Real.log 27) 2).trans
      ((le_max_right (Real.exp 1) _).trans (le_max_left _ _))).trans hxMin.le
  have hx : 0 < x := (Real.exp_pos 1).trans hxe
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxe.le
  have hq1 : 1 ≤ q := by
    dsimp [q]
    simpa only [Real.log_exp] using
      Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1) hx hxe.le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    dsimp [x]
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hinnerPos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    positivity
  have hell : 0 < ell := by
    dsimp [ell]
    apply Real.log_pos
    rw [hlog27D]
    have h27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinnerLower : x ≤ Real.log (27 * D) := by
    rw [hlog27D]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hellLower : q ≤ ell := by
    dsimp [q, ell]
    exact Real.strictMonoOn_log.monotoneOn hx hinnerPos hinnerLower
  have hell1 : 1 ≤ ell := hq1.trans hellLower
  have hinnerUpper : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hellUpper : ell ≤ 2 * q := by
    have h := Real.log_le_log hinnerPos hinnerUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    have hlog2le : Real.log 2 ≤ q := by
      dsimp [q]
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    dsimp [ell, q] at h ⊢
    linarith
  have hsigma : 0 < sourceSigma D d := by
    dsimp [sourceSigma, x, ell]
    positivity
  have hsigma1 : 1 ≤ sourceSigma D d := by
    dsimp [sourceSigma, x, ell]
    have hxp : 1 ≤ x ^ (1 / d) := Real.one_le_rpow hx1 (by positivity)
    have hxp0 : 0 ≤ x ^ (1 / d) := Real.rpow_nonneg hx.le _
    nlinarith [mul_le_mul hxp hell1 zero_le_one hxp0]
  have hlogScalar0 : 0 ≤ Real.log (Real.exp 1 * sourceSigma D d) := by
    apply Real.log_nonneg
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith [mul_le_mul hexp1 hsigma1 zero_le_one (Real.exp_pos 1).le]
  have hlogScalar : Real.log (Real.exp 1 * sourceSigma D d) ≤ 3 * q := by
    have hlogell : Real.log ell ≤ ell - 1 := Real.log_le_sub_one_of_pos hell
    have hexpand : Real.log (Real.exp 1 * sourceSigma D d) =
        1 + (1 / d) * q + Real.log ell := by
      rw [Real.log_mul (Real.exp_ne_zero 1) hsigma.ne', Real.log_exp]
      dsimp [sourceSigma]
      rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' hell.ne',
        Real.log_rpow hx]
      rw [show Real.log x = q by rfl]
      ring
    rw [hexpand]
    have hterm : (1 / d) * q ≤ q := mul_le_of_le_one_left hq.le hinvd
    linarith
  have hellcube : ell ^ 3 ≤ 8 * q ^ 3 := by
    calc
      ell ^ 3 ≤ (2 * q) ^ 3 := by gcongr
      _ = 8 * q ^ 3 := by ring
  have hpacket : ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q ≤
      32 * q ^ 5 := by
    calc
      ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q ≤
          (8 * q ^ 3) * (3 * q) * q := by gcongr
      _ ≤ 32 * q ^ 5 := by nlinarith [sq_nonneg (q ^ 2)]
  have hKΘ : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hC1min.trans hC1) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKΘ.le
      (show 0 ≤ 2 / Θ by positivity)
    calc
      K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
        rw [← Real.rpow_mul hK0.le]
        have : Θ * (2 / Θ) = 2 := by field_simp
        rw [this, Real.rpow_two]
      _ ≤ x ^ (2 / Θ) := hp
  have hlogpow : 32 * q ^ 5 ≤ x ^ δ := by
    have hXlogMin : Xlog ≤ C1min := le_max_right _ _
    have h := hXlog x (hXlogMin.trans hxMin.le)
    change |Real.log x ^ (5 : ℝ)| ≤ (1 / 32) * |x ^ δ| at h
    rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    norm_num [Real.rpow_natCast] at h
    nlinarith
  have hxpow3 : (x ^ (1 / d)) ^ 3 = x ^ (3 / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hfront : x ^ (2 / Θ) * x ^ (3 / d) /
      x ^ (1 - Δ) = x ^ (-η) := by
    rw [← Real.rpow_add hx, div_eq_mul_inv, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx]
    congr 1
    dsimp [η]
    ring
  have halgebra :
      K ^ 2 * sourceSigma D d ^ 3 *
          Real.log (Real.exp 1 * sourceSigma D d) * q /
          x ^ (1 - Δ) =
        (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
          (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by
    dsimp [sourceSigma, ell]
    rw [mul_pow, hxpow3]
    ring
  rw [show Real.log (Real.log D) = q by rfl,
    show Real.log D = x by rfl, halgebra]
  have hright0 : 0 ≤ ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q := by
    positivity
  have hden0 : 0 < x ^ (1 - Δ) := Real.rpow_pos_of_pos hx _
  calc
    (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) ≤
      (x ^ (2 / Θ) * x ^ (3 / d) / x ^ (1 - Δ)) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by
          gcongr
    _ = x ^ (-η) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by rw [hfront]
    _ ≤ x ^ (-η) * (32 * q ^ 5) := by gcongr
    _ ≤ x ^ (-η) * x ^ δ := by gcongr
    _ = x ^ (-δ) := by
      rw [← Real.rpow_add hx]
      congr 1
      dsimp [δ]
      linarith
    _ ≤ x ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ = 1 := by simp
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
set_option autoImplicit false
/-- A positive fixed real cutoff can be paid by an earlier source-separator
constant.  The conclusion is strict, matching the strict source separator. -/
private theorem exists_sourceLargeLog_fixedThreshold
    {Θ : ℝ} (hΘ : 0 < Θ) (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D := by
  let C1min : ℝ := max 1 (Real.log D0)
  refine ⟨C1min, le_max_left _ _, ?_⟩
  intro C1 K D hC1 hK hD hlarge
  have hC10 : 0 ≤ C1 := by
    exact (show (0 : ℝ) ≤ 1 by norm_num).trans ((le_max_left _ _).trans hC1)
  have hKpow : 1 ≤ K ^ Θ :=
    Real.one_le_rpow (by linarith) hΘ.le
  have hlog : Real.log D0 < Real.log D := by
    calc
      Real.log D0 ≤ C1min := le_max_right _ _
      _ ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log D := hlarge
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hD0, Real.exp_log hD] at hexp
  exact hexp
/-- Source-packet specialization.  This is the form consumed by strict Case I;
its only exponent premise is the literal source packet. -/
private theorem exists_sourceLargeLog_fixedThreshold_of_source
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D :=
  exists_sourceLargeLog_fixedThreshold hsrc.hTheta_pos D0 hD0
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ),
        C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K →
        Even M → 2 ≤ M →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
        suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
          suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
            finiteSourceLayer 1 2 M 2 +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2 := by
  have hd1 : 1 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
    have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
    have hseven : 7 < 7 / (1 - Δ) := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    linarith [hsrc.h14_1]
  obtain ⟨L, hL, hfinite⟩ :=
    lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer hH
  obtain ⟨R, hR, _hratio⟩ :=
    proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
  let Amax : ℝ := 1 + 2 * L * R + 12 * R
  have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
  obtain ⟨C1coef, hC1coef, hcoef⟩ :=
    exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
      hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
  obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
    exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_sigmaZero_uniform_even_in_S H hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
  obtain ⟨D12, hD12pos, h12⟩ :=
    exists_sigmaTwelve_internal_contraction_binderUniform_in_S
      (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨D146, hD146pos, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
  obtain ⟨Dσ, hDσpos, hσlarge⟩ := exists_sourceSigma_three_threshold d hsrc.d_pos
  obtain ⟨Drec, hrec⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨Derr, herr⟩ := eventually_atTop.1
    (eventually_caseI_errorEnvelope_transport_uniform_in_S
      H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
  let Dcut : ℝ := max 4 (max D12 (max D146
    (max Dg (max Dσ (max (Drec : ℝ) (Derr : ℝ))))))
  have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨C1cut, hC1cut, hcut⟩ :=
    exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
  let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
  have hC1min : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K M D hC1 hCcommon hK hlocal hM hM2 hlarge hglobal
  have hCBC : CB ≤ C := (le_max_right 3 CB).trans hCcommon
  have hC3 : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
  have hCpos : 0 < C := by linarith
  obtain ⟨hC1one, hcoefC1, hscalarC1, hcaseBC1, hcutC1⟩ :
      1 ≤ C1 ∧ C1coef ≤ C1 ∧ C1scalar ≤ C1 ∧ C1B ≤ C1 ∧ C1cut ≤ C1 := by
    simpa only [C1min, max_le_iff] using hC1
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D by
      by_contra hn
      have hD0 : D = 0 := by omega
      subst D
      norm_num at hlarge
      have hC10 : 0 ≤ C1 :=
        (show (0 : ℝ) ≤ 1 by norm_num).trans (hC1min.trans hC1)
      have hKpow : 0 ≤ K ^ Θ := Real.rpow_nonneg (by linarith) _
      nlinarith [mul_nonneg hC10 hKpow])
  have hDcutD : Dcut < (D : ℝ) := hcut C1 K (D : ℝ) hcutC1 hK hDpos hlarge
  obtain ⟨hD4real, hD12, hD146, hDg, hDσ, hDrecReal, hDerrReal⟩ :
      (4 : ℝ) ≤ D ∧ D12 ≤ D ∧ D146 ≤ D ∧ Dg ≤ D ∧ Dσ ≤ D ∧
        (Drec : ℝ) ≤ D ∧ (Derr : ℝ) ≤ D := by
    simpa only [Dcut, max_le_iff] using hDcutD.le
  have hD4 : 4 ≤ D := by exact_mod_cast hD4real
  have hD3 : 3 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hDrec : Drec ≤ D := by exact_mod_cast hDrecReal
  have hDerr : Derr ≤ D := by exact_mod_cast hDerrReal
  have hσ3 : (3 : ℝ) ≤ sourceSigma (D : ℝ) d := hσlarge _ hDσ
  have h2σ : (2 : ℝ) ≤ sourceSigma (D : ℝ) d := by linarith
  have g := hg D M hDg 2 (by norm_num) h2σ
  let σ : ℝ := sourceSigma (D : ℝ) d
  let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  have hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ := rfl
  have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2 →
      p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
    intro p hp
    simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
  have hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S z) D 2 σ 2 := by
    intro p hp
    exact evenEndpoint_carrier_scale S (by norm_num) (by norm_num [show 4 ≤ D from hD4])
      p (toFull p hp)
  have hrecursiveD := hrec D hDrec S
  have hrecursiveSigma : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
    intro p hp
    exact hrecursiveD 2 (by norm_num) p (toFull p hp)
  have hinheritedFull : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp
    apply lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD4 hz p
    apply Finset.mem_filter.mpr
    exact ⟨(Finset.mem_filter.mp hp).1,
      (nat_lt_natCeil_iff_lt_real (natCast_rpow_one_div_pos (by omega) (2 : ℝ)) hz).2
        (Finset.mem_filter.mp hp).2.2⟩
  have herrorD := herr D hDerr S
  have herror : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
    intro p hp
    exact herrorD M 2 (by norm_num) hinheritedFull
      (hrecursiveD 2 (by norm_num)) p (toFull p hp)
  have hpoint := evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
    S H C K d Δ M D 2 (by norm_num) hM hM2 hD4 hscale hrecursiveSigma herror
      (by
        have hC3' : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
        linarith) hglobal
  have h10 := equation14_10_finset_assembly
    (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
    (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S z) 2 C K Δ M D σ 2
    (ne_of_gt (suzukiVProduct_pos S z))
    (by intro p hp; have hpS := (Finset.mem_filter.mp hp).1
        exact (S.nu_pos_of_prime p (hprime p hpS)
          ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
  have h149 : suzukiActualT S M D z =
      suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / (2 : ℝ))) +
          suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) := by
    simpa [σ] using suzuki_equation14_9_strict (D := D) (z := z) S hM2
      (fun hOdd => (Nat.not_even_iff_odd.mpr hOdd hM).elim) g.hpowerOrder
  have h11 := caseI_evenEndpointSigma11Edge S hM hM2 h2σ hDreal
    g.hpowerS g.hpowerSigma g.hpowerOrder hK hlocal
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp hpw hpv
    have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpw, hpv⟩
    exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      evenEndpoint_carrier_scale S (by norm_num)
        (by norm_num [show 4 ≤ D from hD4]) p hpc⟩
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (M - 1)) (inheritedCoordinate D p) := by
    intro p hp hpw hpv
    have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpw, hpv⟩
    have hcoord := hinheritedFull p hpc
    have hpred : (M - 1) % 2 = 1 := by
      have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
      omega
    have hcoord0 : 0 < inheritedCoordinate D p := by
      simp only [KappaOneModel.parityDomain, hpred, if_pos, Set.mem_Ioi] at hcoord
      norm_num at hcoord
      linarith
    exact (hH.positive _ _ hcoord0).le
  have hEvenLower : 2 + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
    have hnotOdd : ¬ Odd M := fun ho => (Nat.not_even_iff_odd.mpr ho) hM
    simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
  have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
    rw [hH.betaHat_eq]
    exact hEvenLower
  obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
    h12 S C K hK hlocal (by linarith [hCcommon]) D M 2 z hD12
      (by norm_num) hEvenLower (by linarith [hσ3]) h2σ hDreal
      g.hpowerS g.hpowerSigma g.hpowerOrder hz hthreshold hceil hT
      (by
        intro p hp hpw hpv
        have hcp := hceil p hp hpw hpv
        exact claim14_13_pointwise_carrier H (by omega) hcp.1 hcp.2 hd1
          hsrc.hDelta_pos (hT p hp hpw hpv))
  have h12qSupported :
      sigmaTwelve (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ M D σ 2 ≤
        q12.ρ * sigma12InheritedBudget S H M D z C K d Δ 2 +
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ := by
    rw [show suzukiSupportedBelow S z =
      S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
    rw [sigmaTwelve_supportedBelow_eq_full S
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ M D z σ 2
      (by dsimp [z]; exact Nat.le_ceil _)]
    simpa [sigma12EndpointRemainder, caseI1423Sigma12Endpoint] using h12q
  have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
    (by exact_mod_cast hD2) hlarge
  have hend := caseI1423EndpointSourceBounds_evenEndpoint_explicit
    S H C K d Δ L R hH hCpos hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hL hfinite hR _hratio
      D M hD3 hscalarD hM hM2 h2σ
  have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) := by
    simpa [z, σ] using g.hpowerOrder.trans (Nat.le_ceil _)
  have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
    hlarge hM hM2 hzσ
  have hi := (h146 (D : ℝ) hD146).1
  have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
      errorEnvelope H M (D : ℝ) d 2 := by
    apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
    rw [hH.betaHat_eq]
    exact ⟨hEvenLower, by simpa [σ] using h2σ⟩
  have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
    apply hzeroRaw.trans
    have hscale := caseI_claim145Scale_le_transported_remainderUnit S H
      (K := K) (Δ := Δ)
      hH hD3 hCpos hCB.le (by norm_num : (1 : ℝ) ≤ 2) h2σ hEtransport
    simpa only [← mul_assoc, div_mul_cancel₀ _ hCpos.ne'] using hscale
  have hAactual : 0 ≤ CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R := by
    positivity
  have hAupper : CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R ≤ Amax := by
    have hb := caseI_endpointCoefficient_le_commonScale
      (A := (1 : ℝ)) (C := C) (C145 := CB) (K := K) (L := L) (R := R)
      (by norm_num) hC3 (by simpa using hCBC) (by linarith [hL]) (by linarith [hR])
    norm_num at hb
    simpa [Amax] using hb
  obtain ⟨qgap, hqgap, hcoefGap⟩ := hcoef C1 K (D : ℝ)
    (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R)
    hcoefC1 hK (by exact_mod_cast hD2) hAactual hAupper hlarge
  have hqrho : q12.ρ = qgap.ρ := by rw [hq12, hqgap]
  have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ 2 := by
    unfold sigma12InheritedBudget
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hCpos.le (Real.exp_pos _).le)
          (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
      (errorEnvelope_nonneg H M hDreal (by norm_num)
        (hH.positive _ _ (by norm_num)).le)
  have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiVProduct S z * (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
          Real.log ((D : ℝ) ^ (1 / σ))) +
        caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
      (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ 2 := by
    rw [hqrho]
    exact caseI_three_remainders_le_gap hbudget hzeroUnit hend.1 hend.2 hcoefGap
  have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (N := M) S hD4 (by norm_num : (2 : ℝ) ≤ 2) hz
  have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) = 0 := by
    simpa [lemma144_realTau_eq_s_of_caseI hD4 (by norm_num : (2 : ℝ) ≤ 2)] using h2raw
  have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
      ((D : ℝ) ^ (1 / (2 : ℝ))) ≤
      sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (suzukiVProduct S z) 2 M D σ 2 +
        sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S z) C K Δ M D σ 2 := by
    change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ 2 ≤ _
    exact h10
  dsimp [CaseIEvenEndpointSigma11Edge] at h11
  rw [h149, h2]
  linarith [hmiddle, h11, h12qSupported, hside]
