/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_sigmaTwelve_internal_contraction_binderUniform_in_S`, Prove2Me theorem 7108c0ce-511e-5347-8e86-df5705e9a246
  https://prove2.me/theorems/7108c0ce-511e-5347-8e86-df5705e9a246
Submission 2bd6ff00-e25c-4bdd-a7a2-934e1e23edcb by bm,
  submitted 2026-12-23 07:50 UTC, accepted 2026-12-23 07:51 UTC.
Statement by bm, published 2026-12-23 07:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_sigmaTwelve_internal_contraction_binderUniform_in_S`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseISuccessor
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma12NatCeil
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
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
import Theorems.Thm_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_eventually_claim14_6_full_internal_at_sourceSigma
import Theorems.Thm_MathlibNt_SieveTheory_sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed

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
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
@[simp] private theorem lambda_eq_perturb_mul_weightedHat
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) :
    lambda H sign D d ε t =
      (1 + (t + ε) ^ d / Real.log D) ^ t * weightedHat H sign t := by
  norm_num [lambda, weightedHat, Section13HatLayers.kappaHat]
  ac_rfl
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- At κ=1, the normalized endpoint `s⁻¹ Λ₀` is literally the current
source-correct error envelope `E_N`. -/
private theorem one_div_mul_lambda_eq_errorEnvelope
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    (1 / s) * lambda H (ErrorSign.ofDepth N) D d 0 s =
      errorEnvelope H N D d s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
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

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_sigmaTwelve_internal_contraction_binderUniform_in_S
    {H : Section13HatLayers}
    {d Δ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd1 : 1 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ S : BoundingSieve,
      ∀ (C K : ℝ), 2 ≤ K → HasDimensionOneLocalProductBound S K → 0 ≤ C →
      ∀ (D N : ℕ) (s : ℝ) (z : ℕ), D₀ ≤ (D : ℝ) →
      0 < s →
      2 + (ErrorSign.ofDepth N).epsilon ≤ s →
      1 < sourceSigma (D : ℝ) d →
      s ≤ sourceSigma (D : ℝ) d →
      1 < (D : ℝ) →
      2 ≤ (D : ℝ) ^ (1 / s) →
      2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) →
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s) →
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ s →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D) →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) →
        0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) →
        Claim14_13PointwisePremise H N (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) →
      ∃ q : Lemma144StrictFactor,
        q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ) / 2 ∧
        sigmaTwelve S.prodPrimes.primeFactors S.nu
            (fun p => suzukiVProduct S (p : ℝ))
            (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
            (suzukiVProduct S (z : ℝ)) C K Δ N D
            (sourceSigma (D : ℝ) d) s ≤
          sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ *
              sigma12InheritedBudget S H N D z C K d Δ s +
            sigma12EndpointRemainder S H N D z C K d Δ s
              (sourceSigma (D : ℝ) d) ∧
        sigmaTwelve S.prodPrimes.primeFactors S.nu
            (fun p => suzukiVProduct S (p : ℝ))
            (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
            (suzukiVProduct S (z : ℝ)) C K Δ N D
            (sourceSigma (D : ℝ) d) s ≤
          q.ρ * sigma12InheritedBudget S H N D z C K d Δ s +
            sigma12EndpointRemainder S H N D z C K d Δ s
              (sourceSigma (D : ℝ) d) := by
  obtain ⟨D₀, hD₀, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma hH hd1 hΔ0 hΔ1
  refine ⟨D₀, hD₀, ?_⟩
  intro S C K hK hlocal hC D N s z hDlarge hs0 hsLower hσ1 hsσ hD hv2 hw2 hwv hz
    hthreshold hCeil hT h1413
  obtain ⟨_hi, hii, hiii⟩ := h146 (D : ℝ) hDlarge
  let σ : ℝ := sourceSigma (D : ℝ) d
  let a : ℝ := sigma12ContractionMultiplier σ Δ
  let A : ℝ := C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ)
  let B : ℝ := errorEnvelope H N (D : ℝ) d s
  let R : ℝ := (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
      (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ))) * (s / s)
  have h12 := sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
    (S := S) (H := H) (β := (2 : ℝ)) (C := C) (K := K) (d := d) (Δ := Δ)
    (w := (D : ℝ) ^ (1 / σ)) (v := (D : ℝ) ^ (1 / s))
    (s := s) (τ := s) (σ := σ) (N := N) (D := D) (znat := z)
    hH.toSection13HatContract hD hv2 hw2 hwv le_rfl hz rfl rfl
    hthreshold hsσ hK hlocal (by simpa [σ] using hii) hC hΔ0.le
    (by simpa [σ] using hCeil) (by simpa [σ] using hT) (by simpa [σ] using h1413)
  have hint := hiii (ErrorSign.ofDepth N) s hsLower hsσ
  have hintScaled :
      (1 / s) * (∫ t in s..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤ a * B := by
    have hmul := mul_le_mul_of_nonneg_left hint.le (one_div_nonneg.mpr hs0.le)
    calc
      (1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
          (1 / s) * (a * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by
            simpa [σ, a, sigma12ContractionMultiplier] using hmul
      _ = a * ((1 / s) * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by ring
      _ = a * B := by rw [one_div_mul_lambda_eq_errorEnvelope H hs0]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hC (Real.exp_nonneg _)) (suzukiVProduct_pos S (z : ℝ)).le)
      (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
  have hraw :
      sigmaTwelve S.prodPrimes.primeFactors S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ N D σ s ≤
        a * (A * B) + A * R := by
    apply h12.trans
    rw [show C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
        ((Real.log (D : ℝ)) ^ (-Δ) *
          ((1 / s) * (∫ t in s..σ,
            qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
            (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
              (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ))) * (s / s))) =
        A * ((1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) by
            dsimp [A, R]; ring]
    have hinside :
        (1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R ≤
          a * B + R := add_le_add hintScaled (le_refl R)
    calc
      A * ((1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) ≤
          A * (a * B + R) := mul_le_mul_of_nonneg_left hinside hA
      _ = a * (A * B) + A * R := by ring
  obtain ⟨q, hq, haq⟩ := exists_sigma12_sameC_strictFactor hσ1 hΔ1
  have hB : 0 ≤ B := by
    apply errorEnvelope_nonneg H N hD hs0.le
    exact (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hbudget : 0 ≤ A * B := mul_nonneg hA hB
  refine ⟨q, by simpa [σ] using hq, ?_, ?_⟩
  · simpa [σ, a, A, B, R, sigma12InheritedBudget,
      sigma12EndpointRemainder, mul_assoc] using hraw
  · have hρ : a ≤ q.ρ := haq.le
    have hslack : a * (A * B) + A * R ≤ q.ρ * (A * B) + A * R := by
      exact add_le_add (mul_le_mul_of_nonneg_right hρ hbudget) le_rfl
    have hfinal := hraw.trans hslack
    simpa [σ, a, A, B, R, sigma12InheritedBudget,
      sigma12EndpointRemainder, mul_assoc] using hfinal
