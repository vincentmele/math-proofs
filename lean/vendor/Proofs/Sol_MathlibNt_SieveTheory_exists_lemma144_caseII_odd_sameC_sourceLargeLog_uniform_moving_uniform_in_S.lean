/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S`, Prove2Me theorem de49d131-e9f1-5cbc-a6ab-22b5620a9d6f
  https://prove2.me/theorems/de49d131-e9f1-5cbc-a6ab-22b5620a9d6f
Submission 53860e20-d96f-4dd6-9f4d-357887a945be by bm,
  submitted 2026-12-23 07:51 UTC, accepted 2026-12-23 07:53 UTC.
Statement by bm, published 2026-12-23 07:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S`;
  72 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Sourc_53c6a420d106
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim146Quantitative
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIIEndpointGap
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIIFinalBoundary
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_3351379a332a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_60f0f14f6473
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Expli_84ed73e343ba
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144IHInstantiation
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Movin_6510ac96c0af
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSourceRoundedGeometryPacket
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
import Theorems.Thm_MathlibNt_SieveTheory_caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
import Theorems.Thm_MathlibNt_SieveTheory_claim145_caseB_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_eventually_caseII_errorEnvelope_transport_uniform_in_S
import Theorems.Thm_MathlibNt_SieveTheory_eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
import Theorems.Thm_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
import Theorems.Thm_MathlibNt_SieveTheory_exists_sourceSigma_doubleRounded_geometry_threshold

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
/-- The unweighted assertion in Proposition 9.2(iii) follows from weighted
antitonicity, positivity of the domain, and nonnegativity of the layer. -/
private theorem antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (layer β n) (parityDomain β n) := by
  intro s hs t ht hst
  have hs' := parityDomain_subset_closedDomain β n hs
  have ht' := parityDomain_subset_closedDomain β n ht
  have hweighted := (regular hβ n).weighted_antitone hs' ht' hst
  have hscale : s * layer β n t ≤ t * layer β n t :=
    mul_le_mul_of_nonneg_right hst ((regular hβ n).nonneg t ht')
  nlinarith [hscale.trans hweighted, closedDomain_pos hβ hs']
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
private lemma sourceTerm_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := antitoneOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, if_false]
    intro s hs t ht hst
    exact le_rfl
/-- Proposition 9.3, κ=1: the finite source layer itself is antitone on the
exact parity domain. -/
private theorem finiteSourceLayer_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  exact Finset.sum_le_sum fun n _ => sourceTerm_antitone hβ N n hs ht hst
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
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
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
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
private lemma ceilDiv_mul_bounds {D p : ℕ} (hp : 0 < p) :
    D ≤ (D ⌈/⌉ p) * p ∧ (D ⌈/⌉ p) * p ≤ D + p - 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  constructor
  · have hmod := Nat.mod_lt (D + p - 1) hp
    have hdecomp := Nat.div_add_mod (D + p - 1) p
    have hcomm : p * ((D + p - 1) / p) = ((D + p - 1) / p) * p := Nat.mul_comm _ _
    omega
  · exact Nat.div_mul_le_self _ _
private lemma inheritedCoordinate_eq_log_div (D p : ℕ) (hD : 0 < D) (hp : 2 ≤ p) :
    inheritedCoordinate D p = Real.log ((D : ℝ) / p) / Real.log p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  rw [inheritedCoordinate, Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt hD))
    (Nat.cast_ne_zero.mpr (by omega))]
  field_simp [hlogp]
/-- Exact direction and a uniform explicit size bound for the ceiling
perturbation.  The hypothesis `2 * p ≤ D` is the natural-number form of the
range condition `2 ≤ D / p`. -/
private theorem coordinate_bounds {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
    inheritedCoordinate D p ≤ recursiveCoordinate D p ∧
      recursiveCoordinate D p ≤ inheritedCoordinate D p +
        Real.log (3 / 2 : ℝ) / Real.log (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hD0 : 0 < D := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
  have hlowerNat := hmul.1
  have hupperNat := hmul.2
  have hlowerR : (D : ℝ) / p ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast hlowerNat
  have hDdivpos : (0 : ℝ) < (D : ℝ) / p := div_pos (by positivity) hpR
  have hqpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hDdivpos.trans_le hlowerR
  have hloglower : Real.log ((D : ℝ) / p) ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hDdivpos hqpos hlowerR
  have hupperProdR : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (3 / 2 : ℝ) * D := by
    have hraw : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (D : ℝ) + p := by
      have : (D ⌈/⌉ p) * p ≤ D + p := hupperNat.trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hhalf : (2 : ℝ) * p ≤ D := by exact_mod_cast hDp
    linarith
  have hupperR : (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * ((D : ℝ) / p) := by
    calc
      (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ ((3 / 2 : ℝ) * D) / p :=
        (le_div_iff₀ hpR).2 hupperProdR
      _ = (3 / 2 : ℝ) * ((D : ℝ) / p) := by ring
  have hthreepos : (0 : ℝ) < 3 / 2 := by norm_num
  have hrhspos : 0 < (3 / 2 : ℝ) * ((D : ℝ) / p) := mul_pos hthreepos hDdivpos
  have hlogupper : Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ≤
      Real.log ((3 / 2 : ℝ) * ((D : ℝ) / p)) :=
    Real.strictMonoOn_log.monotoneOn hqpos hrhspos hupperR
  rw [inheritedCoordinate_eq_log_div D p hD0 hp]
  constructor
  · exact (div_le_div_iff_of_pos_right hlogp).2 hloglower
  · rw [Real.log_mul (ne_of_gt hthreepos) (ne_of_gt hDdivpos)] at hlogupper
    calc
      Real.log ((D ⌈/⌉ p : ℕ) : ℝ) / Real.log (p : ℝ) ≤
          (Real.log (3 / 2 : ℝ) + Real.log ((D : ℝ) / p)) / Real.log p :=
        (div_le_div_iff_of_pos_right hlogp).2 hlogupper
      _ = Real.log ((D : ℝ) / p) / Real.log p +
          Real.log (3 / 2 : ℝ) / Real.log p := by ring
/-- Proposition 9.3 has exactly the useful direction: since ceiling division
increases the coordinate, antitonicity makes the literal recursive main term no
larger than the source coordinate main term. -/
private theorem finiteSourceLayer_recursive_le_inherited
    {β : ℝ} (hβ : 1 < β) (N D p : ℕ) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
    (hx : inheritedCoordinate D p ∈ KappaOneModel.parityDomain β N)
    (hy : recursiveCoordinate D p ∈ KappaOneModel.parityDomain β N) :
    finiteSourceLayer 1 β N (recursiveCoordinate D p) ≤
      finiteSourceLayer 1 β N (inheritedCoordinate D p) := by
  exact finiteSourceLayer_antitoneOn_parityDomain hβ N hx hy (coordinate_bounds hp hDp).1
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
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiFiniteContinuousLayers.KappaOneModel
/-- A quotient-scale lower bound simultaneously verifies the induction
threshold and that the natural recursive cutoff is at least two. -/
private theorem ceilDiv_ge_threshold_of_scale
    {D p Dmin : ℕ} (hp : 0 < p) (hscale : Dmin * p ≤ D) :
    Dmin ≤ D ⌈/⌉ p := by
  have hfloor : Dmin ≤ D / p := by
    rw [Nat.le_div_iff_mul_le hp]
    simpa [Nat.mul_comm] using hscale
  have hdivceil : D / p ≤ D ⌈/⌉ p := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    apply Nat.div_le_div_right
    omega
  exact hfloor.trans hdivceil
/-- The recursive logarithmic coordinate really parametrizes the natural
endpoint `p` by a real power.  Thus it is admissible for the global IH rather
than merely an unrelated pointwise coordinate. -/
private theorem recursiveCoordinate_power_identity
    {D p : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ D ⌈/⌉ p) :
    (((D ⌈/⌉ p : ℕ) : ℝ) ^ (1 / recursiveCoordinate D p) = (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hqR : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := by positivity
  have hlogp : Real.log (p : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
  have hlogq : Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)))
  rw [Real.rpow_def_of_pos hqR, recursiveCoordinate]
  field_simp [hlogp, hlogq]
  rw [Real.exp_log hpR]
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- On the odd Case-II initial interval, the cubic-endpoint lambda is bounded
by one explicit perturbation factor times the current lambda.  A factor one
would have the wrong direction in general. -/
private theorem lambda_three_le_perturb_three_mul_lambda_caseII
    {H : Section13HatLayers} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hD : 1 < D) (_hd : 0 ≤ d)
    (hs : 0 < s) (hs3 : s ≤ 3) :
    lambda H .plus D d 0 3 ≤
      perturbation D d 0 3 * lambda H .plus D d 0 s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hquot : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le d) hlogD.le
    linarith
  have hpert_s : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    norm_num
    exact Real.one_le_rpow hbase hs.le
  have hpert3 : 0 ≤ perturbation D d 0 3 := by
    rw [perturbation]
    positivity
  rw [lambda_eq_perturb_mul_weightedHat,
      lambda_eq_perturb_mul_weightedHat]
  have hinit3 := hH.initial_plus 3 (by norm_num) (by norm_num)
  norm_num at hinit3
  have hinits := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  norm_num at hinits
  rw [hinit3, hinits]
  have hm := mul_le_mul_of_nonneg_left hpert_s hpert3
  simpa only [perturbation, zero_add, mul_one] using hm
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
/-- Exact production normalization at `κ = 1`. -/
private theorem errorEnvelope_eq_lambda_div_internal
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  exact errorEnvelope_eq_lambda_div H hs
/-- Claim 14.6(i) makes the production error envelope antitone on the matching
parity interval. -/
private theorem errorEnvelope_antitoneOn_of_claim14_6_internal
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  exact errorEnvelope_antitoneOn_of_claim14_6 N hH hD hi
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
private theorem perturbation_div_antitoneOn_lowStrip
    {D d : ℝ} (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D) :
    AntitoneOn (fun t : ℝ => perturbation D d 0 t / t) (Icc 1 3) := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1 : ℝ) 3)
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').continuousAt.continuousWithinAt
  · intro t ht
    have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
  · intro t ht
    have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    have hslope := perturbationSlope_le (D := D) (d := d) (ε := 0)
      (t := t) (σ := 3) hlog hd htI.1 htI.2 (by norm_num) (by norm_num)
    have hslopeThird : perturbationSlope D d 0 t ≤ (1 / 3 : ℝ) := by
      apply hslope.trans
      rw [div_le_iff₀ hlog]
      simpa only [show (3 + 1 : ℝ) = 4 by norm_num] using hlarge
    have hthirdInv : (1 / 3 : ℝ) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) ht0]
      nlinarith [htI.2]
    have hP0 : 0 ≤ perturbation D d 0 t := by
      apply Real.rpow_nonneg
      have hz : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
      simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
    have hderiv := ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').deriv
    have hfun : (fun z => perturbation D d 0 z / z) = perturbation D d 0 / id := by
      funext z
      rfl
    have hderiv' : deriv (fun z => perturbation D d 0 z / z) t =
        (perturbation D d 0 t * perturbationSlope D d 0 t * t -
          perturbation D d 0 t * 1) / t ^ 2 := by
      rw [hfun]
      simpa [perturbationSlope] using hderiv
    rw [hderiv']
    change (perturbation D d 0 t * perturbationSlope D d 0 t * t -
      perturbation D d 0 t * 1) / t ^ 2 ≤ 0
    have hs : perturbationSlope D d 0 t ≤ 1 / t := hslopeThird.trans hthirdInv
    have hnum : perturbation D d 0 t * perturbationSlope D d 0 t * t -
        perturbation D d 0 t * 1 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hs hP0
      have hmul := mul_le_mul_of_nonneg_right this ht0.le
      calc
        perturbation D d 0 t * perturbationSlope D d 0 t * t -
            perturbation D d 0 t * 1 ≤
          perturbation D d 0 t * (1 / t) * t -
            perturbation D d 0 t * 1 := sub_le_sub_right hmul _
        _ = 0 := by field_simp [ht0.ne']; ring
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)
/-- On the odd predecessor's initial strip, the exact Section-13 value
`weightedHat H plus = 1` turns the envelope into `perturbation/t`; for a
large enough recursive argument this quotient is antitone on `[1,3]`. -/
private theorem errorEnvelope_antitoneOn_plus_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {N : ℕ} {D d : ℝ} (hsign : ErrorSign.ofDepth N = .plus)
    (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D) :
    AntitoneOn (errorEnvelope H N D d) (Icc 1 3) := by
  have hpert := perturbation_div_antitoneOn_lowStrip hd hD hlarge
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hWx : weightedHat H (ErrorSign.ofDepth N) x = 1 := by
    rw [hsign]
    have hi := hH.initial_plus x hx0 (by norm_num at hx ⊢; exact hx.2)
    norm_num at hi ⊢
    exact hi
  have hWy : weightedHat H (ErrorSign.ofDepth N) y = 1 := by
    rw [hsign]
    have hi := hH.initial_plus y hy0 (by norm_num at hy ⊢; exact hy.2)
    norm_num at hi ⊢
    exact hi
  rw [errorEnvelope_eq_lambda_div_internal H hy0,
    errorEnvelope_eq_lambda_div_internal H hx0,
    lambda_eq_perturb_mul_weightedHat,
    lambda_eq_perturb_mul_weightedHat, hWy, hWx, mul_one, mul_one]
  exact hpert hx hy hxy
/-- Full coordinate transport.  The minus predecessor is already in the
Claim-14.6(i) interval.  For the plus predecessor, the proof uses the exact
initial formula below `3`, Claim 14.6(i) above `3`, and composes the two bounds
when the coordinate pair crosses `3`. -/
private theorem errorEnvelope_coordinate_transport_full
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {N : ℕ} {D d σ x y : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hxdom : x ∈ KappaOneModel.parityDomain 2 N)
    (hxy : x ≤ y) (hyσ : y ≤ σ) :
    errorEnvelope H N D d y ≤ errorEnvelope H N D d x := by
  rcases Nat.even_or_odd N with hNeven | hNodd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hNeven
    have hnmod : N % 2 = 0 := Nat.even_iff.mp hNeven
    have hx2 : 2 ≤ x := by
      simpa [KappaOneModel.parityDomain, hnmod] using hxdom
    have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
    apply hanti
    · constructor
      · simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2
      · exact hxy.trans hyσ
    · constructor
      · exact (by simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2.trans hxy)
      · exact hyσ
    · exact hxy
  · have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hNodd
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hNodd
    have hx1 : 1 < x := by
      simp [KappaOneModel.parityDomain, hnmod] at hxdom
      norm_num at hxdom ⊢
      exact hxdom
    have hlow := errorEnvelope_antitoneOn_plus_lowStrip hH hsign hd hD hlarge
    by_cases hy3 : y ≤ 3
    · exact hlow ⟨hx1.le, hxy.trans hy3⟩ ⟨hx1.le.trans hxy, hy3⟩ hxy
    · have h3y : 3 < y := lt_of_not_ge hy3
      have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
      by_cases h3x : 3 ≤ x
      · apply hanti
        · constructor
          · rw [hH.betaHat_eq, hsign]
            norm_num [ErrorSign.epsilon]
            exact h3x
          · exact hxy.trans hyσ
        · constructor
          · rw [hH.betaHat_eq, hsign]
            norm_num [ErrorSign.epsilon]
            exact h3y.le
          · exact hyσ
        · exact hxy
      · have hx3 : x < 3 := lt_of_not_ge h3x
        have hlowPart : errorEnvelope H N D d 3 ≤ errorEnvelope H N D d x :=
          hlow ⟨hx1.le, hx3.le⟩ ⟨by norm_num, le_rfl⟩ hx3.le
        have hhighPart : errorEnvelope H N D d y ≤ errorEnvelope H N D d 3 := by
          apply hanti
          · constructor
            · rw [hH.betaHat_eq, hsign]
              norm_num [ErrorSign.epsilon]
            · exact h3y.le.trans hyσ
          · constructor
            · rw [hH.betaHat_eq, hsign]
              norm_num [ErrorSign.epsilon]
              exact h3y.le
            · exact hyσ
          · exact h3y.le
        exact hhighPart.trans hlowPart
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- Uniform lower bound for the odd Case-II error envelope on `1 < s ≤ 3`.
This is what allows all fixed finite endpoint terms divided by `log D` to be
absorbed uniformly as `D → ∞`. -/
private theorem one_third_le_errorEnvelope_caseII
    {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : 1 < D) (hs1 : 1 < s) (hs3 : s ≤ 3) :
    (1 / 3 : ℝ) ≤ errorEnvelope H N D d s := by
  have hs : 0 < s := zero_lt_one.trans hs1
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hq : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le d) hlog.le
    linarith
  have hpert : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    norm_num
    exact Real.one_le_rpow hbase hs.le
  have hinit := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  norm_num at hinit
  rw [errorEnvelope_eq_lambda_div H hs,
      lambda_eq_perturb_mul_weightedHat,
      ErrorSign.ofDepth_of_odd hN, hinit]
  have hinv : (1 / 3 : ℝ) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hs hs3
  have hmul : 1 / s ≤ perturbation D d 0 s / s := by
    exact (div_le_div_iff_of_pos_right hs).2 hpert
  exact hinv.trans (by simpa only [perturbation, zero_add, mul_one] using hmul)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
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
/-- A natural ceiling of `D^(1/s)` with `s ≥ 3` supplies exactly the strict
cubic carrier needed by the odd recurrence. -/
private theorem cube_lt_of_lt_natCeil_rpow
    {D z p : ℕ} {s : ℝ} (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hpz : p < z) :
    p ^ 3 < D := by
  have hs0 : 0 < s := by linarith
  have hx0 : 0 < (D : ℝ) ^ (1 / s) := natCast_rpow_one_div_pos hD s
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (nat_lt_natCeil_iff_lt_real hx0 hz).1 hpz
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hroot_le : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (3 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) :=
    hpRoot.trans_le hroot_le
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr
  have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hcubeR
/-- Natural-ceiling specialization of the actual recurrence. -/
private theorem suzukiActualT_caseI_recurrence_natCeil
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
  apply suzukiActualT_caseI_recurrence_strict S hN
  intro _ p hpz
  exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Pure algebraic endpoint absorption.  After `V(D) ≤ V(z)` and Claim 14.6(i)
provide `E(D,σ) ≤ E(D,s)`, the quantitative gap cancels the source `1/σ`;
the remaining Claim-14.5 factor `1/log D` is absorbed by `hconstant`. -/
private theorem claim145_endpoint_absorbed_by_caseII_gap
    {VD Vz expK Eσ Es L logD σ C C145 Δ gap : ℝ}
    (hVD : 0 ≤ VD) (hV : VD ≤ Vz)
    (hexp : 0 ≤ expK) (hEσ : 0 ≤ Eσ) (hE : Eσ ≤ Es)
    (hL : 0 ≤ L) (hlog : 0 < logD) (hσ : 0 < σ)
    (hΔ1 : Δ ≤ 1) (hC145 : 0 ≤ C145) (hC : 0 ≤ C)
    (hgap : 27 * (1 - Δ) / (32 * σ) ≤ gap)
    (hconstant : C145 ≤ 27 * C * (1 - Δ) * logD / 32) :
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
      Vz * (C * expK * Es * L) * gap := by
  have hVz : 0 ≤ Vz := hVD.trans hV
  have hEs : 0 ≤ Es := hEσ.trans hE
  have hβ : 0 ≤ 1 - Δ := sub_nonneg.mpr hΔ1
  calc
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
        C145 * (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ ≤ (27 * C * (1 - Δ) * logD / 32) *
        (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ = Vz * (C * expK * Es * L) *
        (27 * (1 - Δ) / (32 * σ)) := by
          field_simp [ne_of_gt hlog, ne_of_gt hσ]
    _ ≤ Vz * (C * expK * Es * L) * gap := by gcongr
/-- The sole remaining scalar requirement in endpoint absorption is eventual and
independent of `s`; positivity of the target constant `C` is essential. -/
private theorem exists_claim145_gap_constant_threshold
    {C C145 Δ : ℝ} (hC : 0 < C) (hΔ1 : Δ < 1) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      C145 ≤ 27 * C * (1 - Δ) * Real.log D / 32 := by
  let a : ℝ := 32 * C145 / (27 * C * (1 - Δ))
  let X : ℝ := max 1 a
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hlog : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  have ha : a ≤ Real.log D := (le_max_right 1 a).trans hlog
  have hcoef : 0 < 27 * C * (1 - Δ) := by positivity
  apply (le_div_iff₀ (show (0 : ℝ) < 32 by norm_num)).2
  have hmul : 32 * C145 ≤ Real.log D * (27 * C * (1 - Δ)) :=
    (div_le_iff₀ hcoef).mp (by simpa [a] using ha)
  nlinarith [hmul]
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
private theorem caseII_cubic_carrier_quotient_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp'.1).1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D by nlinarith)
  have hrootOrder : (D : ℝ) ^ (1 / (3 : ℝ)) ≤
      (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) (by norm_num)
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hp'.2.2.trans_le hrootOrder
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
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Terminal algebra: the endpoint-gap comparison removes `B₀` without
changing `C`. -/
private theorem caseII_sameC_of_relative_and_endpoint_gap
    {sourceSum V B₀ finiteLayer scale bracket : ℝ}
    (hB₀ : B₀ ≤ V * (scale * (1 - bracket)))
    (hrelative : sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket)) :
    sourceSum ≤ V * (finiteLayer + scale) := by
  calc
    sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket) := hrelative
    _ ≤ V * (scale * (1 - bracket)) +
          V * (finiteLayer + scale * bracket) := add_le_add_left hB₀ _
    _ = V * (finiteLayer + scale) := by ring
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
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3000000
/-- The source parity indices coincide with the actual recurrence carrier. -/
private theorem sourceParityIndices_eq_actualParityCarrier (n : ℕ) :
    sourceParityIndices n = suzukiActualParityCarrier n := by
  ext m
  simp [sourceParityIndices, suzukiActualParityCarrier]
  omega
/-- A prime below the cubic cutoff has inherited logarithmic coordinate above two. -/
private theorem caseII_raw_inherited_gt_two
    {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ))) :
    2 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (3 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hlogp]
  norm_num [one_div] at hloglt ⊢
  nlinarith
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
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 5000000
private theorem caseII_raw_cubic_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  exact MathlibNt.SieveTheory.caseII_cubic_carrier_quotient_scale
    (D := D) (Dmin := Dmin) (d := d) S hDmin hD
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 5000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hDmin : 2 ≤ Dmin) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (N D : ℕ) (s : ℝ),
        C1min ≤ C1 → 3 ≤ C → 2 ≤ K → 2 ≤ D →
        HasDimensionOneLocalProductBound S K →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Odd N → 3 ≤ N → 1 < s → s ≤ 3 →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin →
        Lemma144CaseIISameCAt S H N D d Δ C K s := by
  have hbeta : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
  have hd7 : 7 < d := by
    have hfrac : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hbeta]
      nlinarith [hsrc.hDelta_pos]
    exact hfrac.trans_lt hsrc.h14_1
  have hd1 : 1 < d := by linarith
  obtain ⟨Dg, _hDg, hg⟩ :=
    exists_sourceSigma_doubleRounded_geometry_threshold d hd1
  obtain ⟨Derr, herrorAt⟩ := eventually_atTop.1
    (eventually_caseII_errorEnvelope_transport_uniform_in_S H hH hd1)
  obtain ⟨Dcoord, hcoordinateAt⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨D146, _hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Cgap, hCgap1, hgap⟩ :=
    exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform hH hsrc
  obtain ⟨Ccase, CB, hCcase0, hCB0, hCaseBAll⟩ :=
    claim145_caseB_uniform_in_S H hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
      hsrc.one_le_theta hH
  obtain ⟨Dconst, _hDconst, hconst3⟩ :=
    exists_claim145_gap_constant_threshold (C := (3 : ℝ)) (C145 := CB)
      (by norm_num) hsrc.hDelta_lt
  let A : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let Dlarge : ℝ := Real.exp (max 1 (3 * A))
  let C1min : ℝ :=
    3 + max 0 Cgap + max 0 Ccase + max 0 Dg +
      (Derr : ℝ) + (Dcoord : ℝ) + max 0 D146 + max 0 Dconst +
      max 0 Dlarge + (Dmin ^ 2 : ℝ)
  have hmGap : 0 ≤ max (0 : ℝ) Cgap := le_max_left _ _
  have hmCase : 0 ≤ max (0 : ℝ) Ccase := le_max_left _ _
  have hmDg : 0 ≤ max (0 : ℝ) Dg := le_max_left _ _
  have hm146 : 0 ≤ max (0 : ℝ) D146 := le_max_left _ _
  have hmConst : 0 ≤ max (0 : ℝ) Dconst := le_max_left _ _
  have hmLarge : 0 ≤ max (0 : ℝ) Dlarge := le_max_left _ _
  have hCmin1 : 1 ≤ C1min := by
    dsimp [C1min]
    nlinarith [hmGap, hmCase, hmDg, hm146, hmConst, hmLarge]
  refine ⟨C1min, hCmin1, ?_⟩
  intro S C1 C K N D s hCmin hC3 hK hD2 hlocal hlarge hN hN3 hs1 hs3 hglobal
  have hCaseB := hCaseBAll S
  have hC10 : 0 ≤ C1 := hCmin1.trans hCmin |>.trans' zero_le_one
  have hK1 : 1 ≤ K := by linarith
  have hKpow : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hsrc.hTheta_pos.le
  have hC1log : C1 < Real.log (D : ℝ) := by
    calc
      C1 = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log (D : ℝ) := hlarge
  have hCminlog : C1min < Real.log (D : ℝ) := hCmin.trans_lt hC1log
  have hDnat1 : 1 < D := by omega
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
  have hD0 : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans hDreal1
  have hlogDlt : Real.log (D : ℝ) < (D : ℝ) := by
    exact (Real.log_le_sub_one_of_pos hD0).trans_lt
      (sub_lt_self _ zero_lt_one)
  have hCminD : C1min < (D : ℝ) := hCminlog.trans hlogDlt
  have hcuts : Cgap ≤ C1min ∧ Ccase ≤ C1min ∧ Dg ≤ C1min ∧
      (Derr : ℝ) ≤ C1min ∧ (Dcoord : ℝ) ≤ C1min ∧ D146 ≤ C1min ∧
      Dconst ≤ C1min ∧ Dlarge ≤ C1min ∧ (Dmin ^ 2 : ℝ) ≤ C1min := by
    dsimp [C1min]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_right (0 : ℝ) Cgap, le_max_right (0 : ℝ) Ccase,
        le_max_right (0 : ℝ) Dg, le_max_right (0 : ℝ) D146,
        le_max_right (0 : ℝ) Dconst, le_max_right (0 : ℝ) Dlarge,
        Nat.cast_nonneg (α := ℝ) Derr, Nat.cast_nonneg (α := ℝ) Dcoord,
        sq_nonneg (Dmin : ℝ)]
  obtain ⟨hCgap, hCcase, hDg, hDerrR, hDcoordR, hD146, hDconst, hDlarge, hDsqR⟩ := hcuts
  have hDg := hDg.trans hCminD.le
  have hDerrR := hDerrR.trans hCminD.le
  have hDcoordR := hDcoordR.trans hCminD.le
  have hD146 := hD146.trans hCminD.le
  have hDconst := hDconst.trans hCminD.le
  have hDlarge := hDlarge.trans hCminD.le
  have hDsq : Dmin ^ 2 ≤ D := by exact_mod_cast hDsqR.trans hCminD.le
  have herrorD := herrorAt D (by exact_mod_cast hDerrR) S
  have hcoordinateD := hcoordinateAt D (by exact_mod_cast hDcoordR) S
  have hCgap := hCgap.trans hCmin
  have hCcase := hCcase.trans hCmin
  have hD4 : 4 ≤ D := by
    have : 4 ≤ Dmin ^ 2 := by nlinarith
    exact this.trans hDsq
  have hDnat1 : 1 < D := by omega
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
  let y : ℕ := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let σ : ℝ := sourceSigma (D : ℝ) d
  have g := hg S D hDg s hs1 hs3
  have hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S y) D Dmin σ 3 := by
    simpa [y, σ] using caseII_raw_cubic_scale (d := d) S hDmin hDsq
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp _hpl hpu
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hrootle : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (y : ℝ) := by
      simpa [y] using Nat.le_ceil ((D : ℝ) ^ (1 / (3 : ℝ)))
    have hpD : (2 : ℝ) * p ≤ (D : ℝ) := by
      have hpyle : (p : ℝ) ≤ (y : ℝ) := hpu.le.trans hrootle
      linarith [g.hyDhalf]
    exact ⟨hp2, by exact_mod_cast hpD⟩
  have hdomains : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
    intro p hpCarrier
    have hp' := hpCarrier
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    have hpFull : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hp'.1).1
    obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
    have hinherited2 : 2 ≤ inheritedCoordinate D p :=
      (caseII_raw_inherited_gt_two hp2 (by omega) (by simpa [y] using hp'.2.2)).le
    have hrec2 : 2 ≤ recursiveCoordinate D p :=
      hinherited2.trans (coordinate_bounds hp2 h2p).1
    have hNm : (N - 1) % 2 = 0 := by
      have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
      omega
    constructor <;> simp [KappaOneModel.parityDomain, *]
  have herror : CaseIIErrorEnvelopeTransport S H N D d :=
    herrorD N s hN hs1 hs3 (by simpa [y, σ] using hdomains)
  have hsource : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
    intro p hpCarrier
    have hp' := hpCarrier
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    have hpFull : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hp'.1).1
    obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
    exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
      hp2 h2p (hdomains p hpCarrier).1 (hdomains p hpCarrier).2
  have hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3 := by
    intro p hpCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S y :=
      (Finset.mem_filter.mp hpCarrier).1
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpSupport).1
    have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
    change (∑ m ∈ sourceParityIndices (N - 1),
      suzukiSourceV S m (D ⌈/⌉ p) p) ≤ _
    rw [sourceParityIndices_eq_actualParityCarrier,
      ← suzukiActualT_eq_parity_sum]
    have hpCarrierFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 3 := by
      exact Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp hpSupport).1, (Finset.mem_filter.mp hpCarrier).2⟩
    exact hglobal (D ⌈/⌉ p) p hqmin hq2 hpPrime.two_le
      (recursiveCoordinate D p) (hdomains p hpCarrier).2
      (by simpa [σ] using hcoordinateD 3 (by norm_num) p hpCarrierFull)
      (recursiveCoordinate_power_identity hpPrime.two_le hq2)
  have hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C K σ σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤
        caseIIOddClaim145Endpoint S d N D := by
    intro _
    have hrec := suzukiActualT_caseI_recurrence_natCeil
      (S := S) (N := N) (D := D) (s := σ)
      (by omega) (by omega) (by simpa [σ] using g.h3σ) rfl
    rw [caseIIOddClaim145Endpoint]
    simp_rw [sourceParityIndices_eq_actualParityCarrier,
      ← suzukiActualT_eq_parity_sum]
    simpa [σ] using le_of_eq hrec.symm
  have hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p := by
    intro p hp
    have hpf : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact (S.nu_pos_of_prime p (Nat.mem_primeFactors.mp hpf).1
      (Nat.mem_primeFactors.mp hpf).2.1).le
  have hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    intro p hp
    have hps : p ∈ suzukiSupportedBelow S y := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hps).1
    have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ D ⌈/⌉ p by omega))
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
    intro p hp _hpl hpu
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact (hH.positive _ _ (by
      have := caseII_raw_inherited_gt_two hp2 hDnat1 hpu
      linarith)).le
  have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
    intro p hp hpl hpu
    obtain ⟨hp2, h2p⟩ := hceil p hp (by simpa [σ] using hpl) hpu
    exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hsrc.hDelta_pos
      (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
  obtain ⟨hi, hii, hiiiAll⟩ := h146 (D : ℝ) hD146
  have hsign3 : 2 + (ErrorSign.ofDepth N).epsilon ≤ (3 : ℝ) := by
    rw [ErrorSign.ofDepth_of_odd hN]
    norm_num [ErrorSign.epsilon]
  have hiii := (hiiiAll (ErrorSign.ofDepth N) 3 hsign3 g.h3σ).le
  have hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ) := by
    apply Real.rpow_nonneg
    have hσ0 : 0 < σ := by dsimp [σ]; linarith [g.h3σ]
    have : 1 / σ ≤ 1 := (div_le_one hσ0).2 (by linarith [g.h3σ])
    linarith
  have hLambda := lambda_three_le_perturb_three_mul_lambda_caseII
    hH.toSection13HatContract hDreal1 (by linarith : 0 ≤ d)
    (zero_lt_one.trans hs1) hs3
  have hE := one_third_le_errorEnvelope_caseII
    (d := d) hH.toSection13HatContract hN hDreal1 hs1 hs3
  have hP : 3 ≤ C * Real.exp (Real.sqrt K) := by
    have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
    calc
      3 ≤ C := hC3
      _ = C * 1 := by ring
      _ ≤ C * Real.exp (Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
  have hPE : 1 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s := by
    nlinarith [mul_le_mul hP hE (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by positivity : 0 ≤ C * Real.exp (Real.sqrt K))]


  have hrelative :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
        caseIIOddClaim145Endpoint S d N D + suzukiVProduct S (z : ℝ) *
          (finiteSourceLayer 1 2 N s +
            (C * Real.exp (Real.sqrt K)) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ) *
              caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ
                (sourceSigma (D : ℝ) d) K) := by
    exact caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
      (σ := σ) (C := C) (C1 := C) (K := K) (ΘK := σ)
      (Δ := Δ) (d := d) (B0 := caseIIOddClaim145Endpoint S d N D) (s := s)
      hH.toSection13HatContract hN (by omega) g.hycube g.hyceil g.hyDhalf
      g.h3σ g.hD g.hDlarge g.hwy g.hy2 g.hyr2 g.hw2 hEndpoint hnu
      (by linarith) hlog hdomains herror hIH
      (by
        rw [hH.toSection13HatContract.betaHat_eq, ErrorSign.ofDepth_of_odd hN]
        norm_num [ErrorSign.epsilon])
      hK hlocal (by simpa [σ] using hii) hsrc.hDelta_pos hsrc.hDelta_lt
      (by simpa [σ] using hceil) hT h1413 hs1 hs3 g.hyrzr g.hyz
      g.hyLower g.hyUpper g.hzceil g.hzr2 g.h3dlog hE hcut hiii
      (by rw [ErrorSign.ofDepth_of_odd hN]; exact hLambda) hP hPE
  have hB := hCaseB C1 K N D (sourceSigma (D : ℝ) d)
    hCcase hK hlocal hD2 (by linarith [g.h3σ]) hlarge le_rfl
  have hendpointClaim : caseIIOddClaim145Endpoint S d N D ≤
      CB * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := by
    simpa [ActualClaim145BoundAt, caseIIOddClaim145Endpoint] using hB
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hlogLarge : 3 * A ≤ Real.log (D : ℝ) := by
    have hmax : max 1 (3 * A) ≤ Real.log (D : ℝ) := by
      apply (Real.le_log_iff_exp_le hD0).2
      exact hDlarge
    exact (le_max_right 1 (3 * A)).trans hmax
  have hcoordLarge : A ≤ (1 / 3 : ℝ) * Real.log (D : ℝ) := by linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    have hexp : 1 / s ≤ (1 : ℝ) := by rw [div_le_one hs0]; exact hs1.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hDreal1.le hexp
  have hzDnat : z ≤ D := by dsimp [z]; exact Nat.ceil_le.mpr hrootD
  have hzD : (z : ℝ) ≤ (D : ℝ) := by exact_mod_cast hzDnat
  have hV := suzukiVProduct_mono_antitone S hzD
  have hsdomain : s ∈ KappaOneModel.parityDomain 2 N := by
    rw [KappaOneModel.parityDomain, Nat.odd_iff.mp hN]
    norm_num
    exact hs1
  have hEtransport := errorEnvelope_coordinate_transport_full
    hH.toSection13HatContract
    (N := N) (D := (D : ℝ)) (d := d) (σ := sourceSigma (D : ℝ) d)
    (x := s) (y := sourceSigma (D : ℝ) d)
    (by linarith) hDreal1 (by simpa [A] using hcoordLarge) hi hsdomain
    (hs3.trans g.h3σ) le_rfl
  have hEσ0 : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) :=
    errorEnvelope_nonneg H N hDreal1 (by linarith [g.h3σ])
      (hH.positive (ErrorSign.ofDepth N) _ (by linarith [g.h3σ])).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) :=
    Real.rpow_nonneg (Real.log_pos hDreal1).le _
  have hVD : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz : claim14_5VProduct S (D : ℝ) ≤ suzukiVProduct S (z : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using hV
  have hconstBase := hconst3 (D : ℝ) hDconst
  have hconstant : CB ≤ 27 * C * (1 - Δ) * Real.log (D : ℝ) / 32 := by
    calc
      CB ≤ 27 * 3 * (1 - Δ) * Real.log (D : ℝ) / 32 := hconstBase
      _ ≤ 27 * C * (1 - Δ) * Real.log (D : ℝ) / 32 := by
        gcongr
  have hgapD := hgap C1 K N D hCgap hK hD2 hlarge hN hN3
  have hscale :
      CB * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
        suzukiVProduct S (z : ℝ) *
          ((C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) *
            (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
              d Δ (sourceSigma (D : ℝ) d) K)) := by
    unfold claim14_5Scale
    simpa [z, mul_assoc] using claim145_endpoint_absorbed_by_caseII_gap
      hVD hVz (Real.exp_pos (Real.sqrt K)).le hEσ0 hEtransport hL
      (Real.log_pos hDreal1) (by linarith [g.h3σ]) hsrc.hDelta_lt.le
      hCB0.le (by linarith : 0 ≤ C) hgapD hconstant
  have hendpoint : caseIIOddClaim145Endpoint S d N D ≤
      suzukiVProduct S (z : ℝ) *
        ((C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) *
          (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
            d Δ (sourceSigma (D : ℝ) d) K)) := hendpointClaim.trans hscale
  dsimp [Lemma144CaseIISameCAt]
  simpa [sourceParityIndices, z] using
    (caseII_sameC_of_relative_and_endpoint_gap
      (scale := C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
        (Real.log (D : ℝ)) ^ (-Δ))
      (bracket := caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
        d Δ (sourceSigma (D : ℝ) d) K)
      hendpoint hrelative)
