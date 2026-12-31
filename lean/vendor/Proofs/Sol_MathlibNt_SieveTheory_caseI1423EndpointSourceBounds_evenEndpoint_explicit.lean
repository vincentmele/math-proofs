/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.caseI1423EndpointSourceBounds_evenEndpoint_explicit`, Prove2Me theorem 25f172a7-1937-56d3-856a-5dac9fa2bfcd
  https://prove2.me/theorems/25f172a7-1937-56d3-856a-5dac9fa2bfcd
Submission a9ee6574-2243-4c7d-af57-e50a49c01328 by bm,
  submitted 2026-12-23 07:37 UTC, accepted 2026-12-23 07:39 UTC.
Statement by bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_caseI1423EndpointSourceBounds_evenEndpoint_explicit`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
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
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
private lemma evenEndpoint_sigma11_front
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]
private lemma evenEndpoint_sigma11_budget
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hll : 0 < logLog) (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hll, ne_of_gt hσ]
private lemma evenEndpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤ logD ^ (-Δ) / (logLog * σ) := by
  exact MathlibNt.SieveTheory.caseI_endpoint_sigma11_normalization
    K σ logσ logD logLog Δ hlog hll hσ hscalar hpowe
private lemma evenEndpoint_sigma12_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog ≤ R * E0 * V * logD * 12 := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ ^ 2 := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V := by positivity
  calc
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ ^ 2) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ ^ 2) *
        (V * 2 * R * σ * logσ * E0) :=
      mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by ring
    _ ≤ (12 * R * E0 * V) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 := by ring
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_caseI1423EndpointSourceBounds_evenEndpoint_explicit
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ M : ℕ, Even M → 2 ≤ M →
      finiteSourceLayer 1 2 (M - 1) 1 ≤
        L * H.T (ErrorSign.ofDepth M).opposite 1)
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * Real.log (Real.exp 1 * σ))) :
    ∀ (D M : ℕ), 3 ≤ D →
        K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
            Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
            Real.log (Real.log (D : ℝ)) /
            (Real.log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
        Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
        let σ := sourceSigma (D : ℝ) d
        let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
        let B := sigma12InheritedBudget S H M D z C K d Δ 2
        suzukiVProduct S z *
            (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
              Real.log ((D : ℝ) ^ (1 / σ))) ≤
            (6 * L * R / (C * Real.exp (Real.sqrt K))) *
              caseI1423RemainderUnit B (D : ℝ) σ ∧
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
            (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := Real.exp (Real.sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D M hD3 hscalar hM hM2 h2σ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  let E0 := errorEnvelope H M (D : ℝ) d 2
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hlog1 : 1 < Real.log (D : ℝ) := by
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he
  have hll : 0 < Real.log (Real.log (D : ℝ)) := Real.log_pos hlog1
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H M hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)).le
  have hrev := hratio (ErrorSign.ofDepth M) 2 σ (by norm_num) h2σ
  have hfin := hfinite M hM hM2
  have htransport : finiteSourceLayer 1 2 (M - 1) 1 ≤
      L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : 2 * H.T (ErrorSign.ofDepth M) 2 ≤ E0 := by
      dsimp [E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + (2 : ℝ) ^ d / Real.log (D : ℝ) := by
        have : 0 ≤ (2 : ℝ) ^ d / Real.log (D : ℝ) :=
          div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase (by norm_num : (0 : ℝ) ≤ 2)
      have hsp : 1 * (2 * H.T (ErrorSign.ofDepth M) 2) ≤
          (1 + (2 : ℝ) ^ d / Real.log (D : ℝ)) ^ (2 : ℝ) *
            (2 * H.T (ErrorSign.ofDepth M) 2) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (by norm_num) hTpos.le)
      simpa [errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (M - 1) 1 ≤
          L * H.T (ErrorSign.ofDepth M).opposite 1 := hfin
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) *
          (2 * H.T (ErrorSign.ofDepth M) 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        norm_num at hquot
        have hA : 0 ≤ R * (σ * Real.log (Real.exp 1 * σ)) := by positivity
        calc
          H.T (ErrorSign.ofDepth M).opposite 1 ≤
              R * (σ * Real.log (Real.exp 1 * σ)) * H.T (ErrorSign.ofDepth M) 2 := hquot
          _ ≤ R * (σ * Real.log (Real.exp 1 * σ)) *
              (2 * H.T (ErrorSign.ofDepth M) 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hTpos.le]) hA
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
      2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract M (D := (D : ℝ)) (d := d) (Δ := Δ)
        (s := (2 : ℝ)) hD (by norm_num)
    norm_num [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hfixed
    norm_num [proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth M).opposite 1 /
        H.T (ErrorSign.ofDepth M) 2 :=
      div_nonneg (hH.positive _ _ (by norm_num)).le
        (hH.positive _ _ (by norm_num)).le
    have hpow : (2 : ℝ) ^ Δ ≤ 2 := by
      calc
        (2 : ℝ) ^ Δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
        _ = 2 := by norm_num
    have hfac : (2 : ℝ) ^ Δ *
        (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) ≤
        2 * (R * (σ * Real.log (Real.exp 1 * σ))) :=
      mul_le_mul hpow hrev hratio0 (by positivity)
    calc
      qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
          (2 : ℝ) ^ Δ *
            (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) * E0 := hfixed
      _ ≤ (2 * (R * (σ * Real.log (Real.exp 1 * σ)))) * E0 :=
        mul_le_mul_of_nonneg_right hfac hE0
      _ = 2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring

  have hpowden : (Real.log (D : ℝ)) ^ (1 - Δ) ≤ Real.log (D : ℝ) := by
    calc
      (Real.log (D : ℝ)) ^ (1 - Δ) ≤ (Real.log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith)
      _ = Real.log (D : ℝ) := by norm_num
  have hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
          (Real.log (D : ℝ)) ^ (-Δ) * (Real.log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (Real.log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (Real.log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
      Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ) :=
    (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    have hnorm := evenEndpoint_sigma11_normalization K σ
      (Real.log (Real.exp 1 * σ)) (Real.log (D : ℝ))
      (Real.log (Real.log (D : ℝ))) Δ hlog hll hσ0 hscalarMul hpowe
    have hL0 : 0 ≤ L := by linarith [hL]
    have hR0 : 0 ≤ R := by linarith [hR]
    calc
      suzukiVProduct S z *
          (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
            (Real.log (D : ℝ) / σ)) =
          6 * suzukiVProduct S z * (K ^ 2 * σ / Real.log (D : ℝ)) *
            finiteSourceLayer 1 2 (M - 1) 1 :=
        evenEndpoint_sigma11_front _ _ _ _ _ hlog hσ0
      _ ≤ 6 * suzukiVProduct S z * (K ^ 2 * σ / Real.log (D : ℝ)) *
          (L * R * (σ * Real.log (Real.exp 1 * σ)) * E0) := by
        apply mul_le_mul_of_nonneg_left htransport
        exact mul_nonneg
          (mul_nonneg (by norm_num) (suzukiVProduct_pos S (z : ℝ)).le)
          (div_nonneg (mul_nonneg (sq_nonneg K) hσ0.le) hlog.le)
      _ = 6 * L * R * suzukiVProduct S z * E0 *
          (K ^ 2 * σ ^ 2 * Real.log (Real.exp 1 * σ) / Real.log (D : ℝ)) := by ring
      _ ≤ 6 * L * R * suzukiVProduct S z * E0 *
          ((Real.log (D : ℝ)) ^ (-Δ) /
            (Real.log (Real.log (D : ℝ)) * σ)) := by
        apply mul_le_mul_of_nonneg_left hnorm
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hL0) hR0)
              (suzukiVProduct_pos S (z : ℝ)).le) hE0
      _ = A11 * caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
        dsimp [A11, E, E0, caseI1423RemainderUnit, sigma12InheritedBudget]
        exact evenEndpoint_sigma11_budget L R C (Real.exp √K)
          (suzukiVProduct S (z : ℝ))
          (errorEnvelope H M (D : ℝ) d 2) ((Real.log (D : ℝ)) ^ (-Δ))
          (Real.log (Real.log (D : ℝ))) σ hC (Real.exp_pos _) hll hσ0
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
    exact evenEndpoint_sigma12_algebra
      (qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2)
      (suzukiVProduct S (z : ℝ)) K R σ (Real.log (Real.exp 1 * σ)) E0
      (Real.log (Real.log (D : ℝ))) (Real.log (D : ℝ))
      (by linarith [hR]) hσ0 hE0 (suzukiVProduct_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul
