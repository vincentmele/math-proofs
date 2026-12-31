/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.caseI1423EndpointSourceBounds_sharp_of_source`, Prove2Me theorem c8b584a3-5fa0-511d-bd23-0cb33a138866
  https://prove2.me/theorems/c8b584a3-5fa0-511d-bd23-0cb33a138866
Submission 037c3741-5065-4f7a-bd5f-c68e2891633c by bm,
  submitted 2026-12-23 07:39 UTC, accepted 2026-12-23 07:40 UTC.
Statement by bm, published 2026-12-23 07:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_caseI1423EndpointSourceBounds_sharp_of_source`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Expli_84ed73e343ba
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Remainder1423
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma12NatCeil
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma_531b76cd9b45
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition13_cadd22e61ef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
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

section
namespace MathlibNt.SieveTheory
/-- Normalize the Case-I sigma-eleven scalar factor using the sigma-cubed bound. -/
private lemma caseI_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm
end MathlibNt.SieveTheory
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
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
/-- The endpoint value `q_D^∓(s)` is bounded by a factor independent of `D`
times the inherited envelope.  This is the source-order comparison required by
`Σ₁₂`; the fixed factor can subsequently be absorbed by the existing strict
source-order gap. -/
private theorem caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (N : ℕ) {D d Δ s : ℝ} (hD : 1 < D) (hs : 2 ≤ s) :
    qD H (ErrorSign.ofDepth N).opposite D d Δ s ≤
      caseISigma12QDFixedFactor H N Δ s * errorEnvelope H N D d s := by
  let sign := ErrorSign.ofDepth N
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hz : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
    linarith
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := zero_le_one.trans hbase
  have hpow :
      (1 + s ^ d / Real.log D) ^ (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ s := by
    exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hTcur : 0 < H.T sign s := hH.positive sign s hs0
  have hTcur_ne : H.T (ErrorSign.ofDepth N) s ≠ 0 := by
    simpa [sign] using hTcur.ne'
  have hTdelay : 0 ≤ H.T sign.opposite (s - 1) :=
    (hH.positive sign.opposite (s - 1) hsm0).le
  have hratio : 0 ≤ (s / (s - 1)) ^ Δ :=
    Real.rpow_nonneg (div_nonneg hs0.le hsm0.le) _
  have hcore :
      (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ s * s := by
    calc
      (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) ≤
          (1 + s ^ d / Real.log D) ^ s * (s - 1) :=
        mul_le_mul_of_nonneg_right hpow hsm0.le
      _ ≤ (1 + s ^ d / Real.log D) ^ s * s :=
        mul_le_mul_of_nonneg_left (by linarith)
          (Real.rpow_nonneg hbase0 s)
  unfold qD errorEnvelope Section13HatLayers.kappaHat
  dsimp [caseISigma12QDFixedFactor, sign]
  norm_num [Real.rpow_one]
  have hscaled := mul_le_mul_of_nonneg_right hcore (mul_nonneg hTdelay hratio)
  calc
    (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) *
          (s / (s - 1)) ^ Δ =
        ((1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1)) *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
            (s / (s - 1)) ^ Δ) := by ring
    _ ≤ ((1 + s ^ d / Real.log D) ^ s * s) *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
            (s / (s - 1)) ^ Δ) := hscaled
    _ = ((s / (s - 1)) ^ Δ *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
            H.T (ErrorSign.ofDepth N) s)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            H.T (ErrorSign.ofDepth N) s) := by
      have hcancel :
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
              H.T (ErrorSign.ofDepth N) s) *
            H.T (ErrorSign.ofDepth N) s =
          H.T (ErrorSign.ofDepth N).opposite (s - 1) :=
        div_mul_cancel₀ _ hTcur_ne
      rw [show ((s / (s - 1)) ^ Δ *
              (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
                H.T (ErrorSign.ofDepth N) s)) *
            ((1 + s ^ d / Real.log D) ^ s * s *
              H.T (ErrorSign.ofDepth N) s) =
          ((1 + s ^ d / Real.log D) ^ s * s * (s / (s - 1)) ^ Δ) *
            ((H.T (ErrorSign.ofDepth N).opposite (s - 1) /
                H.T (ErrorSign.ofDepth N) s) *
              H.T (ErrorSign.ofDepth N) s) by ring, hcancel]
      ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
/-- The logarithm in both Lemma-8.7 endpoints is exactly `log D / σ`. -/
private theorem log_rpow_one_div_sourceSigma
    {D d : ℝ} (hD : 0 < D) :
    Real.log (D ^ (1 / sourceSigma D d)) =
      Real.log D / sourceSigma D d := by
  rw [Real.log_rpow hD]
  ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 2000000
private lemma endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]
private lemma endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring
private lemma endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]
private lemma endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  exact MathlibNt.SieveTheory.caseI_endpoint_sigma11_normalization
    K σ logσ logD logLog Δ hlog hll hσ hscalar hpowe
/-- Transport and normalize the sigma-eleven scalar estimate into its budget. -/
private lemma endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ
/-- Pointwise sigma-eleven endpoint bound from transport and scalar estimates. -/
private theorem caseI1423_endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
  rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD]
  have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) / Real.log (D : ℝ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) /
        (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    exact endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
      hscalarMul hpowe
  exact endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
    hlog hσ0 hC (Real.exp_pos _) hll
    (suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
    hL hR hE0 htransport hnorm
/-- Convert the sigma-twelve front estimate and scalar bound into the final budget. -/
private lemma caseI1423_endpoint_sigma12_final_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V / σ := by positivity
  calc
    q * σ * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ) *
        (V * 2 * R * σ * logσ * E0) :=
          mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V / σ) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by
          field_simp [ne_of_gt hσ]
          ring
    _ ≤ (12 * R * E0 * V / σ) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 / σ := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 3000000
private theorem endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  exact MathlibNt.SieveTheory.caseI1423_endpoint_sigma11_bound
    S H C K d Δ L R N D s hC hD hlog hll hσ0 hL hR hE0 htransport hscalarMul hpowe
private lemma endpoint_sigma12_final_algebra_pointwise
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  exact MathlibNt.SieveTheory.caseI1423_endpoint_sigma12_final_algebra
    q V K R σ logσ E0 logLog logD hR hσ hE0 hV hLogLog hfront hscalar
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_caseI1423EndpointSourceBounds_sharp_of_source
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ (N : ℕ) (s : ℝ), 2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)))
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * Real.log (Real.exp 1 * σ))) :
    ∀ (D N : ℕ) (s : ℝ), 3 ≤ D →
      K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
          Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
          Real.log (Real.log (D : ℝ)) /
          (Real.log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
      2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      s ≤ sourceSigma (D : ℝ) d →
      let σ := sourceSigma (D : ℝ) d
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      let B := sigma12InheritedBudget S H N D z C K d Δ s
      caseI1423Sigma11Endpoint S N D z K s σ ≤
          (6 * L * R / (C * Real.exp (Real.sqrt K))) *
            caseI1423RemainderUnit B (D : ℝ) σ ∧
        caseI1423Sigma12Endpoint S H N D z C K d Δ s σ ≤
          (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := Real.exp (Real.sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D N s hD3 hscalar hN hs hdom
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hdelta : (s / (s - 1)) ^ Δ ≤ 2 := by
    have hb : s / (s - 1) ≤ 2 := by
      apply (div_le_iff₀ hsm0).2
      linarith
    have hb1 : 1 ≤ s / (s - 1) := by
      apply (le_div_iff₀ hsm0).2
      linarith
    calc
      (s / (s - 1)) ^ Δ ≤ (2 : ℝ) ^ Δ :=
        Real.rpow_le_rpow (zero_le_one.trans hb1) hb hΔ0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
      _ = 2 := by norm_num
  intro hsσ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let T := H.T (ErrorSign.ofDepth N) s
  let E0 := errorEnvelope H N (D : ℝ) d s
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    have : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 this
  have hσ2 : 2 ≤ σ := hs.trans hsσ
  have hσ0 : 0 < σ := by linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H N hD hs0.le
      (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hrev := hratio (ErrorSign.ofDepth N) s σ hs hsσ
  have hfin := hfinite N s hN hs hdom
  have htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth N) s hs0
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : s * T ≤ E0 := by
      dsimp [T, E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + s ^ d / Real.log (D : ℝ) := by
        have : 0 ≤ s ^ d / Real.log (D : ℝ) := div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase hs0.le
      have hsp := mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le hTpos.le)
      simpa [E0, errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
          L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := hfin
      _ ≤ L * (s * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        exact mul_le_mul_of_nonneg_right (by linarith)
          (hH.positive _ _ hsm0).le
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * (s * T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [T, proposition131iiiReverseRatio] at hquot ⊢
        nlinarith [hquot, hTpos.le]
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s ≤
      2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract N (D := (D : ℝ)) (d := d) (Δ := Δ) (s := s) hD hs
    apply hfixed.trans
    dsimp [caseISigma12QDFixedFactor]
    dsimp [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1) /
        H.T (ErrorSign.ofDepth N) s := by
      exact div_nonneg (hH.positive _ _ hsm0).le (hH.positive _ _ hs0).le
    have hfac : (s / (s - 1)) ^ Δ *
        (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
          H.T (ErrorSign.ofDepth N) s) ≤
        2 * (R * (σ * Real.log (Real.exp 1 * σ))) := by
      exact mul_le_mul hdelta hrev hratio0 (by positivity)
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hfac) hE0
  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact ((Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he).le
  have hpowden : (Real.log (D : ℝ)) ^ (1 - Δ) ≤ Real.log (D : ℝ) := by
    calc
      (Real.log (D : ℝ)) ^ (1 - Δ) ≤ (Real.log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ = Real.log (D : ℝ) := by norm_num
  have hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
          (Real.log (D : ℝ)) ^ (-Δ) * (Real.log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (Real.log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (Real.log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
      Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ) := by
    exact (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · exact endpoint_sigma11_bound S H C K d Δ L R N D s hC
      (by linarith : 0 < (D : ℝ)) hlog hll hσ0
      (by linarith [hL]) (by linarith [hR]) (by simpa [E0] using hE0)
      (by simpa [σ, E0] using htransport)
      (by simpa [σ] using hscalarMul) hpowe
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12Mul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) :=
      hscalarMul.trans hpowden
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact endpoint_sigma12_final_algebra_pointwise
      (qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s)
      (suzukiVProduct S (z : ℝ)) K R σ
      (Real.log (Real.exp 1 * σ)) E0 (Real.log (Real.log (D : ℝ)))
      (Real.log (D : ℝ)) (by linarith [hR] : 0 ≤ R) hσ0 hE0
      (suzukiVProduct_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul
