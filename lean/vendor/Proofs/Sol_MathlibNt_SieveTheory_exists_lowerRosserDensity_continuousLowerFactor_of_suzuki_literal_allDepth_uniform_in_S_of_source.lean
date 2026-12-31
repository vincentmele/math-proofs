/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source`, Prove2Me theorem 5cba864a-d835-5b46-965a-04607cbdf723
  https://prove2.me/theorems/5cba864a-d835-5b46-965a-04607cbdf723
Submission 0f6217b8-010f-4c80-85a4-138f0e893ea6 by bm,
  submitted 2026-12-23 07:55 UTC, accepted 2026-12-23 07:56 UTC.
Statement by bm, published 2026-12-23 07:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source`;
  50 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Small_96c9f1e1084a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Sourc_53c6a420d106
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiContinuousLow_f7587c37abe1
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOneAllD
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIIFinalBoundary
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIIFinalProducer
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Expli_84ed73e343ba
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Liter_2085d3b9ec4e
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Movin_6510ac96c0af
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144NoDminMovingBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma12NatCeil
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma147LowerFiniteFactor
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiVnSemanticResolution
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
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
import Theorems.Thm_MathlibNt_SieveTheory_claim145_caseA_highS_actual_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_claim145_caseA_lowS_actual_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_claim145_caseB_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_claim145_odd_lowStrip_smallLog_actual_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_exists_claim14_5Bound_caseA_boundedK_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even
import Theorems.Thm_MathlibNt_SieveTheory_lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
import Theorems.Thm_MathlibNt_SieveTheory_suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
open MeasureTheory intervalIntegral
open scoped Interval
noncomputable section
private lemma eps_succ_add (n : ℕ) : eps (n + 1) + eps n = 1 := by
  unfold eps
  omega
private lemma eps_succ_succ_add (n : ℕ) : eps (n + 2) + eps (n + 1) = 1 := by
  simpa [Nat.add_assoc] using eps_succ_add (n + 1)
private lemma parityDomain_subset_closedDomain (β : ℝ) (n : ℕ) :
    parityDomain β n ⊆ closedDomain β n := by
  intro s hs
  change β - ((n % 2 : ℕ) : ℝ) ≤ s
  unfold parityDomain at hs
  split at hs
  · simp only [Set.mem_Ioi] at hs
    norm_num [*]
    linarith
  · simp only [Set.mem_Ici] at hs ⊢
    have hn : n % 2 = 0 := by omega
    rw [hn]
    norm_num at hs ⊢
    exact hs
private lemma closedDomain_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} {s : ℝ}
    (hs : s ∈ closedDomain β n) : 0 < s := by
  unfold closedDomain eps at hs
  simp only [Set.mem_Ici] at hs
  have heN : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have he : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ heN)
  linarith
private lemma lower_mem (β s : ℝ) (n : ℕ) :
    lower β s n ∈ Set.Icc (β + eps n) (β + n) := by
  unfold lower
  constructor
  · apply le_min
    · exact le_max_right _ _
    · have : eps n ≤ n := by
        unfold eps
        omega
      have hcast : (eps n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [add_comm] using add_le_add_left hcast β
  · exact min_le_right _ _
private lemma lower_mono (β : ℝ) (n : ℕ) : Monotone (fun s => lower β s n) := by
  intro s t hst
  exact min_le_min_right _ (max_le_max_right _ hst)
private lemma lower_continuous (β : ℝ) (n : ℕ) : Continuous (fun s => lower β s n) := by
  unfold lower
  exact (continuous_id.max continuous_const).min continuous_const
/-- Continuity of a variable-lower-endpoint integral, requiring continuity
only on the compact interval actually traversed. -/
private lemma continuousOn_integral_to_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun x => ∫ t in x..b, f t) (Set.Icc a b) := by
  have hInt : IntegrableOn f (Set.uIcc a b) := by
    simpa only [Set.uIcc_of_le hab] using hf.integrableOn_Icc
  simpa only [Set.uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval_left hInt
private lemma shifted_mem_previous {β : ℝ} {n : ℕ} {t : ℝ}
    (ht : β + eps (n + 2) ≤ t) : t - 1 ∈ closedDomain β (n + 1) := by
  unfold closedDomain
  simp only [Set.mem_Ici]
  have he := eps_succ_succ_add n
  have heR : (eps (n + 2) : ℝ) + eps (n + 1) = 1 := by exact_mod_cast he
  linarith
private lemma regular_zero (β : ℝ) : Regular β 0 := by
  constructor
  · exact continuousOn_const
  · simp [layer]
  · intro a ha b hb hab
    simp [layer]
private lemma regular_one {β : ℝ} (hβ : 1 < β) : Regular β 1 := by
  let a : ℝ := β - 1
  let b : ℝ := β + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hF : ContinuousOn (fun x => ∫ _t in x..b, (1 : ℝ)) (Set.Icc a b) :=
    continuousOn_integral_to_const hab continuousOn_const
  have hmin_cont : ContinuousOn (fun s => min s b) (closedDomain β 1) :=
    (continuous_id.min continuous_const).continuousOn
  have hmin_map : Set.MapsTo (fun s => min s b) (closedDomain β 1) (Set.Icc a b) := by
    intro s hs
    change a ≤ min s b ∧ min s b ≤ b
    constructor
    · apply le_min
      · simpa [closedDomain, eps, a] using hs
      · exact hab
    · exact min_le_right _ _
  have hnum : ContinuousOn (fun s => ∫ _t in min s b..b, (1 : ℝ))
      (closedDomain β 1) := by
    change ContinuousOn ((fun x => ∫ _t in x..b, (1 : ℝ)) ∘ fun s => min s b)
      (closedDomain β 1)
    exact hF.comp hmin_cont hmin_map
  constructor
  · rw [show layer β 1 = (fun s => s⁻¹ * ∫ _t in min s b..b, (1 : ℝ)) by
      funext s; rfl]
    exact (continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))).mul hnum
  · intro s hs
    rw [layer]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (intervalIntegral.integral_nonneg (min_le_right _ _) (by simp))
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    apply intervalIntegral.integral_mono_interval
        (min_le_min_right b hst) (min_le_right _ _) le_rfl
    · filter_upwards [] with x
      norm_num
    · exact continuous_const.intervalIntegrable _ _
private lemma regular_step {β : ℝ} (hβ : 1 < β) (n : ℕ)
    (ih : Regular β (n + 1)) : Regular β (n + 2) := by
  let a : ℝ := β + eps (n + 2)
  let b : ℝ := β + (n + 2)
  let g : ℝ → ℝ := fun t => layer β (n + 1) (t - 1)
  have hab : a ≤ b := by
    dsimp [a, b]
    have : eps (n + 2) ≤ n + 2 := by unfold eps; omega
    have hcast : (eps (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast this
    simpa [add_comm, Nat.cast_add, Nat.cast_ofNat] using add_le_add_left hcast β
  have hg : ContinuousOn g (Set.Icc a b) := by
    apply ih.continuous.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact shifted_mem_previous ht.1
  have hg_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ g t := by
    intro t ht
    exact ih.nonneg _ (shifted_mem_previous ht.1)
  have hF : ContinuousOn (fun x => ∫ t in x..b, g t) (Set.Icc a b) :=
    continuousOn_integral_to_const hab hg
  have hnum : Continuous (fun s => ∫ t in lower β s (n + 2)..b, g t) := by
    apply hF.comp_continuous (lower_continuous β (n + 2))
    intro s
    simpa [a, b] using lower_mem β s (n + 2)
  constructor
  · have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (closedDomain β (n + 2)) :=
      continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))
    rw [show layer β (n + 2) =
      (fun s => s⁻¹ * ∫ t in lower β s (n + 2)..b, g t) by funext s; rfl]
    exact hinv.mul hnum.continuousOn
  · intro s hs
    rw [layer]
    have hl := lower_mem β s (n + 2)
    have hI : 0 ≤ ∫ t in lower β s (n + 2)..(β + (n + 2 : ℕ)),
        layer β (n + 1) (t - 1) :=
      intervalIntegral.integral_nonneg hl.2 (by
        intro t ht
        apply hg_nonneg t
        constructor
        · exact hl.1.trans ht.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using ht.2)
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (by simpa [Nat.cast_add, Nat.cast_ofNat] using hI)
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    have hmono :
        (∫ x in lower β t (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1)) ≤
        ∫ x in lower β s (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1) := by
      apply intervalIntegral.integral_mono_interval
          (lower_mono β (n + 2) hst) (lower_mem β t (n + 2)).2 le_rfl
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
        apply hg_nonneg x
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1.le
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (lower_mem β s (n + 2)).2]
        apply hg.mono
        intro x hx
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
    simpa [Nat.cast_add, Nat.cast_ofNat] using hmono
/-- κ=1 basic regularity on the closed envelope; hence, in particular, on the
exact source parity domain. -/
private theorem regular {β : ℝ} (hβ : 1 < β) (n : ℕ) : Regular β n := by
  induction n using Nat.twoStepInduction with
  | zero => exact regular_zero β
  | one => exact regular_one hβ
  | more n _ ih => exact regular_step hβ n ih
private theorem nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ parityDomain β n, 0 ≤ layer β n s := by
  intro s hs
  exact (regular hβ n).nonneg s (parityDomain_subset_closedDomain β n hs)
/-- The specialized κ=1 model is definitionally the source-correct general layer. -/
private theorem layer_eq_suzukiLayer (β : ℝ) (n : ℕ) (s : ℝ) :
    layer β n s = MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer 1 β n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one =>
      simp [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.baseLower,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
  | more n _ ih =>
      rw [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer]
      have hinv : s⁻¹ = (s ^ (1 : ℝ))⁻¹ := by norm_num
      rw [← hinv]
      have hlower : lower β s (n + 2) =
          MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.recursionLower β s (n + 2) := rfl
      rw [hlower]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [ih]
      norm_num [MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
end

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open KappaOneModel
noncomputable section
private lemma parityDomain_eq_of_mod_eq {β : ℝ} {m n : ℕ}
    (h : m % 2 = n % 2) : parityDomain β m = parityDomain β n := by
  simp only [parityDomain, h]
private lemma sourceTerm_nonneg {β : ℝ} (hβ : 1 < β) (N n : ℕ)
    {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    rw [← layer_eq_suzukiLayer]
    apply nonneg_on_parityDomain hβ n s
    rwa [parityDomain_eq_of_mod_eq h]
  · simp [h]
/-- Proposition 9.3, κ=1: finite source layers are nonnegative on their exact
Suzuki parity domains. -/
private theorem finiteSourceLayer_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ finiteSourceLayer 1 β N s := by
  unfold finiteSourceLayer
  exact Finset.sum_nonneg fun n _ => sourceTerm_nonneg hβ N n hs
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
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
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
@[simp] private theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl
/-- The recursive presentation above is exactly Suzuki's displayed finite
parity sum, not an unbounded series or a depth scan. -/
private theorem suzukiActualT_eq_parity_sum (S : BoundingSieve) (N D z : ℕ) :
    suzukiActualT S N D z =
      ∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z := by
  induction N using Nat.twoStepInduction with
  | zero =>
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp [suzukiActualParityCarrier] at hn
      omega
  | one =>
      have hc : suzukiActualParityCarrier 1 = {1} := by
        ext n
        simp [suzukiActualParityCarrier]
        omega
      rw [hc]
      simp [suzukiActualT]
  | more n ih ih1 =>
      rw [suzukiActualT_add_two, ih]
      simp only [suzukiActualParityCarrier, Finset.sum_filter,
        Finset.sum_range_succ]
      have hsame : (n + 2) % 2 = n % 2 := by omega
      have hflip : (n + 1) % 2 ≠ n % 2 := by omega
      simp [hsame, hflip]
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
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
open Asymptotics
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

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
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The Claim-14.5 scale is nonnegative on its source domain.  This permits
branch constants to be enlarged without hiding any analytic premise. -/
private theorem claim14_5Scale_nonneg_on_source_domain
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s : ℝ}
    (hH : Section13HatSourceContract H) (hD : 2 ≤ D) (hs : 2 ≤ s) :
    0 ≤ claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by
    exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hσ : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by linarith
  have hV : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa only [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  unfold claim14_5Scale
  positivity
/-- Enlarging the multiplicative constant preserves the actual Claim bound. -/
private theorem ActualClaim145BoundAt.mono_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s C C' : ℝ}
    (hH : Section13HatSourceContract H) (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hCC' : C ≤ C')
    (h : ActualClaim145BoundAt S H N D d Δ K s C) :
    ActualClaim145BoundAt S H N D d Δ K s C' := by
  exact h.trans (mul_le_mul_of_nonneg_right hCC'
    (claim14_5Scale_nonneg_on_source_domain S H hH hD hs))
/-- Honest assembly of source Case A, including the bounded-`K` range. -/
private theorem claim145_caseA_closed_of_boundedK_lowS_highS
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ K0 CA : ℝ}
    (hbounded : Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA)
    (hlow : Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA)
    (hhigh : Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA) :
    ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      ActualClaim145BoundAt S H N D d Δ K s CA := by
  intro K N D s hK hlocal hD hs hsmall
  by_cases hKK0 : K ≤ K0
  · exact hbounded K N D s hK hKK0 hlocal hD hs hsmall
  · have hK0K : K0 ≤ K := (lt_of_not_ge hKK0).le
    rcases le_total s (Real.sqrt K / Real.log K) with hlowS | hhighS
    · exact hlow K N D s hK0K hlocal hD hs hlowS hsmall
    · exact hhigh K N D s hK0K hlocal hD hs hhighS hsmall
/-- Complete source-disjunction assembler.  Case A may have a `C1`-dependent
constant `CA`; Case B uses a constant `CB` selected independently of `C1`.
The final public constant is their maximum. -/
private theorem claim145_actual_of_source_disjunction
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ C1min CA CB K s : ℝ} {N D : ℕ}
    (hH : Section13HatSourceContract H)
    (hC1 : C1min ≤ C1) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hA : ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      ActualClaim145BoundAt S H N D d Δ K s CA)
    (hB : Claim145CaseBClosed S H d Δ Θ C1min CB)
    (hregime : Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) :
    ActualClaim145BoundAt S H N D d Δ K s (max CA CB) := by
  rcases hregime with hsmall | hlargeS
  · exact (hA K N D s hK hlocal hD hs hsmall).mono_constant
      S H hH hD hs (le_max_left _ _)
  · by_cases hsmall : Real.log (D : ℝ) ≤ C1 * K ^ Θ
    · exact (hA K N D s hK hlocal hD hs hsmall).mono_constant
        S H hH hD hs (le_max_left _ _)
    · have hlargeD : C1 * K ^ Θ < Real.log (D : ℝ) := lt_of_not_ge hsmall
      exact (hB C1 K N D s hC1 hK hlocal hD hs hlargeD hlargeS).mono_constant
        S H hH hD hs (le_max_right _ _)
/-- End-to-end branch assembly.  This theorem accepts exactly three completed
Case-A leaves (bounded `K`, large-`K` low `s`, and large-`K` high `s`) plus the
completed Case-B leaf, and returns the literal source disjunction.  None of the
four inputs may be replaced by a scalar target, logarithmic gain, or endpoint-
only theorem. -/
private theorem claim145_actual_of_closed_source_branches
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ K0 C1min CA CB K s : ℝ} {N D : ℕ}
    (hH : Section13HatSourceContract H)
    (hC1 : C1min ≤ C1) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hbounded : Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA)
    (hlow : Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA)
    (hhigh : Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA)
    (hB : Claim145CaseBClosed S H d Δ Θ C1min CB)
    (hregime : Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) :
    ActualClaim145BoundAt S H N D d Δ K s (max CA CB) := by
  apply claim145_actual_of_source_disjunction S H hH hC1 hK hlocal hD hs
    (claim145_caseA_closed_of_boundedK_lowS_highS S H hbounded hlow hhigh)
    hB hregime
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3000000
/-- The source parity indices coincide with the actual recurrence carrier. -/
private theorem sourceParityIndices_eq_actualParityCarrier (n : ℕ) :
    sourceParityIndices n = suzukiActualParityCarrier n := by
  ext m
  simp [sourceParityIndices, suzukiActualParityCarrier]
  omega
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The production Euler product decreases when its cutoff is enlarged. -/
private theorem claim14_5VProduct_le_suzukiVProduct
    (S : BoundingSieve) {z D : ℝ} (hzD : z ≤ D) :
    claim14_5VProduct S D ≤ suzukiVProduct S z := by
  simpa only [claim14_5VProduct, suzukiVProduct] using
    (suzukiVProduct_mono_antitone S hzD)
/-- Concrete normalization from the production Claim-14.5 bound to the
Lemma-14.4 right-hand side.  The only scalar input is the literal inequality
needed after unfolding the already-defined production scale. -/
private theorem ActualClaim145BoundAt.to_lemma144_moving_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ))
    (hscalar : C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤ C)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hsig : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by
    by_cases hodd : N % 2 = 1
    · rw [KappaOneModel.parityDomain, if_pos hodd] at hs
      norm_num at hs
      exact lt_trans zero_lt_one hs
    · rw [KappaOneModel.parityDomain, if_neg hodd] at hs
      exact lt_of_lt_of_le (by norm_num) hs
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hV := claim14_5VProduct_le_suzukiVProduct S hzD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz0 : 0 ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) :=
    (suzukiVProduct_pos S _).le
  have hratio0 : 0 ≤ C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) :=
    div_nonneg hC145 (mul_pos hlog hsig).le
  have hmain := finiteSourceLayer_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2) N hs
  change suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K s at hclaim
  apply hclaim.trans
  unfold claim14_5Scale
  calc
    C145 * (claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ))
        = claim14_5VProduct S (D : ℝ) *
            (C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) *
              Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
                (Real.log (D : ℝ)) ^ (-Δ)) := by ring
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
      gcongr
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 N s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmain) hVz0
/-- The Claim-14.5 scalar is uniformly bounded on the full source range
`D ≥ 2`; no eventual-`D` threshold is used. -/
private theorem claim145_uniform_scalar_normalization
    (C145 d : ℝ) (hC145 : 0 ≤ C145) (hd : 0 < d) :
    0 ≤ claim145UniformNormalizationConstant C145 d ∧
      ∀ D : ℕ, 2 ≤ D →
        C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
          claim145UniformNormalizationConstant C145 d := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hinner2 : 1 < Real.log (27 * (2 : ℝ)) := by
    have harg : 0 < 27 * (2 : ℝ) := by norm_num
    apply (Real.lt_log_iff_exp_lt harg).2
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hsigma2 : 0 < sourceSigma 2 d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hlog2 _) (Real.log_pos hinner2)
  have hden2 : 0 < Real.log 2 * sourceSigma 2 d := mul_pos hlog2 hsigma2
  constructor
  · exact div_nonneg hC145 hden2.le
  intro D hD
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : 0 < (D : ℝ) := by positivity
  have hlogD : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlog_mono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hDpos hDreal
  have hrpow_mono :
      (Real.log (2 : ℝ)) ^ (1 / d) ≤
        (Real.log (D : ℝ)) ^ (1 / d) :=
    Real.rpow_le_rpow hlog2.le hlog_mono (by positivity)
  have h27mono : (27 : ℝ) * 2 ≤ 27 * (D : ℝ) := by nlinarith
  have hlog27Dpos : 0 < Real.log (27 * (D : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog27mono :
      Real.log (27 * (2 : ℝ)) ≤ Real.log (27 * (D : ℝ)) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < 27 * (2 : ℝ) by norm_num)
      (show 0 < 27 * (D : ℝ) by positivity) h27mono
  have hloglog_mono :
      Real.log (Real.log (27 * (2 : ℝ))) ≤
        Real.log (Real.log (27 * (D : ℝ))) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < Real.log (27 * (2 : ℝ)) by linarith [hinner2])
      hlog27Dpos hlog27mono
  have hsigma_mono : sourceSigma 2 d ≤ sourceSigma (D : ℝ) d := by
    unfold sourceSigma
    exact mul_le_mul hrpow_mono hloglog_mono
      (Real.log_pos hinner2).le (Real.rpow_nonneg hlogD.le _)
  have hden_mono :
      Real.log 2 * sourceSigma 2 d ≤
        Real.log (D : ℝ) * sourceSigma (D : ℝ) d :=
    mul_le_mul hlog_mono hsigma_mono hsigma2.le hlogD.le
  exact div_le_div_of_nonneg_left hC145 hden2 hden_mono
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
/-- The three Case-A branches with thresholds and coefficient selected before
any bounding sieve. -/
private theorem exists_claim145_caseA_closed_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1 : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 CA : ℝ, 2 ≤ K0 ∧ 0 < CA ∧
      ∀ S : BoundingSieve,
        Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA := by
  obtain ⟨Klow, hKlow, hlow⟩ := claim145_caseA_lowS_actual_uniform_in_S H hH
    hC1.le hΘ (by linarith) hsource hΔ0.le hΔ1.le
  obtain ⟨Khigh, hKhigh, hhigh⟩ := claim145_caseA_highS_actual_uniform_in_S H hH
    hC1 hΘ.le hΔ0.le hΔ1.le hgap
  let K0 : ℝ := max Klow Khigh
  have hK0 : 2 ≤ K0 := hKlow.trans (le_max_left _ _)
  obtain ⟨Cbounded, hCbounded, hbounded⟩ :=
    exists_claim14_5Bound_caseA_boundedK_uniform_in_S H hH hd2 hC1.le hΘ.le
      (show 1 ≤ K0 by linarith)
  let CA : ℝ := max Cbounded 1
  have hCA : 0 < CA := hCbounded.trans_le (le_max_left _ _)
  refine ⟨K0, CA, hK0, hCA, ?_⟩
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro K N D s hK hKK hlocal hD hs hsmall
    have hb := hbounded S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      (by linarith) hKK hlocal hD rfl hs hsmall
    have hb' : ActualClaim145BoundAt S H N D d Δ K s Cbounded := by
      simpa only [ActualClaim145BoundAt, Claim14_5Bound, Nat.ceil_natCast] using hb
    exact hb'.mono_constant S H hH hD hs (le_max_left _ _)
  · intro K N D s hKK hlocal hD hs hsupper hsmall
    have hKlowK : Klow ≤ K := (le_max_left Klow Khigh).trans hKK
    exact (hlow S K N D s hKlowK hlocal hD hs hsupper hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)
  · intro K N D s hKK hlocal hD hs hslower hsmall
    have hKhighK : Khigh ≤ K := (le_max_right Klow Khigh).trans hKK
    exact (hhigh S K N D s hKhighK hlocal hD hs hslower hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)
/-- Complete source Claim 14.5 uniformly in the varying bounding sieve. -/
private theorem claim145_source_actual_of_uniform_caseB_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ C1min CB : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1pos : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ)
    (hC1 : C1min ≤ C1)
    (hB : ∀ S : BoundingSieve, Claim145CaseBClosed S H d Δ Θ C1min CB) :
    ∃ C145 : ℝ, 0 < C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s →
        (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
          sourceSigma (D : ℝ) d ≤ s) →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨K0, CA, _hK0, hCA, hallA⟩ :=
    exists_claim145_caseA_closed_uniform_in_S H hH hd2 hC1pos hΘ hsource
      hΔ0 hΔ1 hgap
  refine ⟨max CA CB, hCA.trans_le (le_max_left _ _), ?_⟩
  intro S K N D s hK hlocal hD hs hregime
  rcases hallA S with ⟨hbounded, hlow, hhigh⟩
  exact claim145_actual_of_closed_source_branches S H hH hC1 hK hlocal hD hs
    hbounded hlow hhigh (hB S) hregime
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- On the production parity domain the natural power ceiling never exceeds
`D`.  This is the endpoint-order premise of the actual Claim-14.5 bridge. -/
private theorem natCeil_rpow_le_self_on_parityDomain
    {N D : ℕ} {s : ℝ} (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 N) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hs1 : 1 < s := by
    by_cases hodd : N % 2 = 1
    · simp [KappaOneModel.parityDomain, hodd] at hs
      norm_num at hs ⊢
      exact hs
    · have hs2 : 2 ≤ s := by
        simpa [KappaOneModel.parityDomain, hodd] using hs
      linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  apply Nat.ceil_le.mpr
  calc
    (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one hs0).2 hs1.le)
    _ = (D : ℝ) := Real.rpow_one _
/-- The actual Claim-14.5 regime gives the moving Lemma-14.4 target at any
positive common constant dominating the explicit normalization constant. -/
private theorem actualClaim145_to_moving_at_common_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply ActualClaim145BoundAt.to_lemma144_moving_of_scalar S H hC145 hH hD hs
    (by exact_mod_cast natCeil_rpow_le_self_on_parityDomain hD hs)
  · exact (claim145_uniform_scalar_normalization C145 d hC145 hd).2 D hD |>.trans hCnorm
  · exact hclaim
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
/-- Equation (14.4), together with the source range `Δ₀ ≤ 1` and `Δ ≥ 0`,
forces the auxiliary exponent to exceed two.  In particular the `1 ≤ Θ`
condition used by the uniform Case-B logarithmic bookkeeping is not an added
hypothesis. -/
private theorem Claim145SourceParameterPacket.two_lt_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hgap_le : Δ₀ - Δ ≤ 1 := by linarith [h.delta0_le_one, h.delta_nonneg]
  have htwo_div : 2 / Θ < 1 := by linarith [h.equation14_4]
  rw [div_lt_iff₀ h.theta_pos] at htwo_div
  simpa using htwo_div
private theorem Claim145SourceParameterPacket.one_le_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    1 ≤ Θ := (show (1 : ℝ) < 2 by norm_num).trans h.two_lt_theta |>.le
/-- The same packet supplies the positive high-coordinate exponent gap. -/
private theorem Claim145SourceParameterPacket.highS_gap
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    0 < d - 2 * Θ := by
  have := h.equation14_3
  rw [div_lt_div_iff₀ h.d_pos h.theta_pos] at this
  linarith
namespace SuzukiClaim145SourceParameters
variable {d Δ Θ : ℝ}
private theorem d_pos (h : SuzukiClaim145SourceParameters d Δ Θ) : 0 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr h.hDelta_lt
  exact (div_pos (by norm_num) hden).trans h.h14_1
private theorem toGeneric (h : SuzukiClaim145SourceParameters d Δ Θ) :
    Claim145SourceParameterPacket 1 Δ d Θ where
  delta0_le_one := le_rfl
  delta_nonneg := h.hDelta_pos.le
  d_pos := h.d_pos
  theta_pos := h.hTheta_pos
  equation14_3 := h.h14_3
  equation14_4 := by simpa using h.h14_4
end SuzukiClaim145SourceParameters
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- Fully inhabited Suzuki Claim 14.5 with its final constants chosen before a
varying bounding sieve, as required by the source dependence in Lemma 14.4. -/
private theorem exists_claim145_source_complete_uniform_in_S
    (H : Section13HatLayers)
    {Δ₀ Δ d Θ : ℝ}
    (hparam : Claim145SourceParameterPacket Δ₀ Δ d Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 : ℝ, 0 < C145 ∧
          ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            2 ≤ D → 2 ≤ s →
            (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
              sourceSigma (D : ℝ) d ≤ s) →
            ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨C1min, CB, hC1min, hCB, hB⟩ :=
    claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hparam.one_le_theta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro C1 hC1
  have hC1pos : 0 < C1 := hC1min.trans_le hC1
  have hd2 : 2 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have hseven : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hden]
      nlinarith
    linarith
  exact claim145_source_actual_of_uniform_caseB_uniform_in_S H hH hd2 hC1pos
    hparam.theta_pos hparam.equation14_3 hΔ0 hΔ1 hparam.highS_gap hC1 hB
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 5000000
/-- The same-constant Case-II bound implies the literal actual recurrence bound. -/
private theorem caseII_sameCAt_to_literal_moving
    (S : BoundingSieve) (H : Section13HatLayers)
    {M D : ℕ} {d Δ C K s : ℝ}
    (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  dsimp [Lemma144CaseIISameCAt] at h
  rw [suzukiActualT_eq_parity_sum, ← sourceParityIndices_eq_actualParityCarrier]
  exact h
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3000000
private theorem caseII_sameCAt_to_literal_moving_uniform
    (S : BoundingSieve) (H : Section13HatLayers)
    {M D : ℕ} {d Δ C K s : ℝ}
    (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  exact caseII_sameCAt_to_literal_moving S H h
/-- Literal all-depth, cutoff-two Lemma 14.4 uniformly in the bounding sieve.

The source order is encoded in the conclusion:
`source data → C1min → C1 → C145, Clow, C → S,K,N,D,s`.
The printed Claim-14.5 region (`2 ≤ s`) and its complement are preserved.  On
odd successor depths the non-source-large low strip `1 < s < 2` is routed to
the explicit extension above; no false `2 ≤ s` is manufactured.  The remaining
source-large complement is split into Case II (`s ≤ 3`), the even endpoint
`s = 2`, and strict Case I.  The induction threshold is literally `2`; there is
no `Dmin` induction or eventual quantifier.

The sole premise is the exact complete Claim-14.5 uniform-in-`S` producer. -/
private theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hclaimUniform : Claim145SourceCompleteUniformInS H d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  obtain ⟨C1claim, _CBclaim, hC1claim, _hCBclaim, hclaimAll⟩ := hclaimUniform
  obtain ⟨C1strict, CBstrict, hC1strict, hCBstrict, hstrictAll⟩ :=
    exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
      H hH hsrc
  obtain ⟨C1even, CBeven, hC1even, hCBeven, hevenAll⟩ :=
    exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
      H hH hsrc
  obtain ⟨C1caseII, hC1caseII, hcaseIIAll⟩ :=
    exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
      H hH hsrc (show 2 ≤ (2 : ℕ) by omega)
  let C1min : ℝ := max 1 (max C1claim (max C1strict (max C1even C1caseII)))
  have hC1min : 0 < C1min := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  have hparts :
      C1claim ≤ C1 ∧ C1strict ≤ C1 ∧ C1even ≤ C1 ∧ C1caseII ≤ C1 := by
    have hm : max C1claim (max C1strict (max C1even C1caseII)) ≤ C1 :=
      (le_max_right 1 _).trans (show C1min ≤ C1 from hC1)
    simpa only [max_le_iff] using hm
  obtain ⟨C145, hC145, hclaim⟩ := hclaimAll C1 hparts.1
  have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
  obtain ⟨Clow, hClow, hlow⟩ :=
    claim145_odd_lowStrip_smallLog_actual_uniform_in_S H hH hC10
      hsrc.hTheta_pos hsrc.d_pos hsrc.h14_3 hsrc.hDelta_pos.le hsrc.hDelta_lt.le
  let C : ℝ := max 3 (max CBstrict (max CBeven
    (max (lemma144BaseOneGlobalConstant Δ)
      (max (claim145UniformNormalizationConstant C145 d)
        (claim145UniformNormalizationConstant Clow d)))))
  have hC3 : 3 ≤ C := le_max_left _ _
  have hCstrict : max 3 CBstrict ≤ C := by
    apply max_le hC3
    exact (le_max_left CBstrict _).trans (le_max_right 3 _)
  have hCeven : max 3 CBeven ≤ C := by
    apply max_le hC3
    exact (le_max_left CBeven _).trans
      ((le_max_right CBstrict _).trans (le_max_right 3 _))
  have hCbase : lemma144BaseOneGlobalConstant Δ ≤ C := by
    exact (le_max_left (lemma144BaseOneGlobalConstant Δ) _).trans
      ((le_max_right CBeven _).trans
        ((le_max_right CBstrict _).trans (le_max_right 3 _)))
  have hCnorm : claim145UniformNormalizationConstant C145 d ≤ C := by
    exact (le_max_left (claim145UniformNormalizationConstant C145 d) _).trans
      ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
        ((le_max_right CBeven _).trans
          ((le_max_right CBstrict _).trans (le_max_right 3 _))))
  have hClowNorm : claim145UniformNormalizationConstant Clow d ≤ C := by
    exact (le_max_right (claim145UniformNormalizationConstant C145 d) _).trans
      ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
        ((le_max_right CBeven _).trans
          ((le_max_right CBstrict _).trans (le_max_right 3 _))))
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal
  apply lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even S H
    hC145.le hsrc.d_pos hCnorm hH hsrc.hDelta_lt hCbase hK hlocal
  · intro N D s hN hD hs hregime
    exact hclaim S K N D s hK hlocal hD hs hregime
  · intro M D s hM hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
    exact hstrictAll S C1 C K M D s hparts.2.1 hCstrict hK hlocal hM
      hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
  · intro M D hMeven hM hsSigma hlarge hglobal
    exact hevenAll S C1 C K M D hparts.2.2.1 hCeven hK hlocal hMeven hM
      hlarge hglobal
  · intro N D s hN hD hsdom hsSigma hz hside hglobal
    have hodd : Odd (N + 1) := hside.1
    have hM3 : 3 ≤ N + 1 := by
      have hmod : (N + 1) % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have hs1 : 1 < s := by
      have hs1' : (2 : ℝ) - 1 < s := by
        simpa [KappaOneModel.parityDomain, Nat.odd_iff.mp hodd] using hsdom
      norm_num at hs1' ⊢
      exact hs1'
    by_cases hlarge : C1 * K ^ Θ < Real.log (D : ℝ)
    · apply caseII_sameCAt_to_literal_moving_uniform S H
      exact hcaseIIAll S C1 C K (N + 1) D s hparts.2.2.2 hC3 hK hD
        hlocal hlarge hodd hM3 hs1 hside.2 (by simpa using hglobal)
    · have hsmall : Real.log (D : ℝ) ≤ C1 * K ^ Θ := le_of_not_gt hlarge
      by_cases hs2 : 2 ≤ s
      · exact actualClaim145_to_moving_at_common_constant S H hC145.le
          hsrc.d_pos hCnorm hH hD hsdom
          (hclaim S K (N + 1) D s hK hlocal hD hs2 (Or.inl hsmall))
      · exact actualClaim145_to_moving_at_common_constant S H hClow
          hsrc.d_pos hClowNorm hH hD hsdom
          (hlow S K (N + 1) D s hK hodd hlocal hD hs1
            (le_of_not_ge hs2) hsmall)
/-- Historical compatibility name for the uniform cutoff-two, moving-range,
natural-ceiling specialization of Suzuki Lemma 14.4.  Despite `literal` in the
identifier, the conclusion is restricted to `x ≤ sourceSigma D d`; it is not the
full printed all-`s ∈ I_N` statement.  The Claim 14.5 producer is constructed
internally from the source parameter packet. -/
private theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  have hclaim : Claim145SourceCompleteUniformInS H d Δ Θ := by
    simpa only [Claim145SourceCompleteUniformInS] using
      (exists_claim145_source_complete_uniform_in_S H hsrc.toGeneric
        hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hH)
  exact exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
    H hH hsrc hclaim
/-- Scope-faithful public name for the theorem above: all depths, but only the
moving range `x ≤ sourceSigma D d` and the rounded natural cutoff. -/
private theorem exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 :=
  exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
    H hH hsrc
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- On a natural cutoff, Suzuki's `V(z)` product is the discrete Euler product
used by the exact lower-Rosser identity. -/
private theorem sourceDiscreteEuler_eq_suzukiVProduct_nat
    (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z = suzukiVProduct S (z : ℝ) := by
  unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
  congr 1
  ext p
  simp
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Finset
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D →
              ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
                2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
                let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
                let N := 2 * ((suzukiSupportedBelow S z).card + 1)
                suzukiVProduct S (z : ℝ) *
                    (suzukiContinuousLowerFactor s -
                      C * Real.exp (Real.sqrt K) *
                        errorEnvelope H N (D : ℝ) d s *
                          (Real.log (D : ℝ)) ^ (-Δ)) ≤
                  lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  obtain ⟨C1min, hC1min, hheadline⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC3, hall⟩ := hheadline C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal D hD s hs hsSigma hz2
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let N : ℕ := 2 * ((suzukiSupportedBelow S z).card + 1)
  have hNeven : Even N := by
    dsimp [N]
    exact even_two_mul _
  have hN1 : 1 ≤ N := by
    dsimp [N]
    omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.even_iff.mp hNeven, hs]
  have hzD : z ≤ D := by
    dsimp [z]
    exact natCeil_rpow_le_self_on_parityDomain hD hsdom
  have hSuzuki := hall S K hK hlocal N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hdensity := lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    S (show 1 < D by omega) hzD
  have hEuler := sourceDiscreteEuler_eq_suzukiVProduct_nat S z
  have hfactor :
      suzukiContinuousLowerFactor s ≤ suzukiFiniteLowerFactor N s := by
    dsimp only [N]
    exact suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
      hH (suzukiSupportedBelow S z) hs
  have hV : 0 ≤ suzukiVProduct S (z : ℝ) :=
    (suzukiVProduct_pos S (z : ℝ)).le
  have hfactorV := mul_le_mul_of_nonneg_left hfactor hV
  dsimp only [z, N] at hSuzuki hdensity hEuler hfactorV ⊢
  rw [suzukiFiniteLowerFactor] at hfactorV
  rw [hdensity, hEuler]
  linarith
