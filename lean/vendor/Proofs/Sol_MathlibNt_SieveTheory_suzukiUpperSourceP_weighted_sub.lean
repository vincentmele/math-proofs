/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.suzukiUpperSourceP_weighted_sub`, Prove2Me theorem 0f1dcb00-9a7e-5a22-9eb8-0f95c5d00777
  https://prove2.me/theorems/0f1dcb00-9a7e-5a22-9eb8-0f95c5d00777
Submission e0eecb34-f2e6-4360-ae4a-8ce7aa70a3ac by bm,
  submitted 2026-12-23 07:46 UTC, accepted 2026-12-23 07:47 UTC.
Statement by bm, published 2026-12-23 07:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourceP_weighted_sub`;
  29 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiContinuousLow_f7587c37abe1
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEvenSourceLayerRealLimit
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteLowerBoundaryLimit
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteSourceLayerEvenLimit
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLowerSieveFac_21cdcad336ec
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_ae07e30bc63a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_f93f98db51d0
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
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
import Theorems.Thm_MathlibNt_SieveTheory_mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
import Theorems.Thm_MathlibNt_SieveTheory_suzukiLowerBoundaryLimit_eq_zero_of_sourceContract
import Theorems.Thm_MathlibNt_SieveTheory_suzukiProposition118SourceQ_shift_intervalIntegrable
import Theorems.Thm_MathlibNt_SieveTheory_suzukiProposition118SourceTMinus_weighted_sub
import Theorems.Thm_MathlibNt_SieveTheory_suzukiProposition118SourceTPlus_weighted_sub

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
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
/-- Proposition 9.2(ii), nonnegativity on the exact parity domain, for κ=1. -/
private theorem suzukiLayer_one_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ suzukiParityDomainOne β n, 0 ≤ suzukiLayer 1 β n s := by
  simpa only [KappaOneModel.layer_eq_suzukiLayer] using
    KappaOneModel.nonneg_on_parityDomain hβ n
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end

section
open scoped Classical BigOperators ENNReal
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
/-- Every even layer is nonnegative on the lower parity domain `s ≥ 2`. -/
private theorem suzukiLayer_one_two_even_nonneg {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * (k + 1)) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne,
    SuzukiFiniteContinuousLayers.KappaOneModel.parityDomain, hs]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- Suzuki's `B=0` is exactly normalization of the even lower mass to one. -/
private theorem suzukiLowerBoundaryLimit_eq_zero_iff :
    suzukiLowerBoundaryLimit = 0 ↔ suzukiEvenSourceLowerLayerLimit 2 = 1 := by
  unfold suzukiLowerBoundaryLimit
  constructor <;> intro h <;> linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
@[simp] private theorem suzukiProposition118SourceTMinus_eq (s : ℝ) :
    suzukiProposition118SourceTMinus s = suzukiEvenSourceLowerLayerLimit s := rfl
/-- Every odd source layer is nonnegative on its exact source domain `s > 1`. -/
private theorem suzukiLayer_one_two_odd_nonneg {s : ℝ} (hs : 1 < s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * k + 1) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain]
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval ENNReal
open Finset Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000
/-- Equivalently, the even source mass at the lower boundary is normalized to
one. -/
private theorem suzukiProposition118SourceTMinus_at_two_eq_one
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceTMinus 2 = 1 := by
  rw [suzukiProposition118SourceTMinus_eq]
  exact suzukiLowerBoundaryLimit_eq_zero_iff.mp
    (suzukiLowerBoundaryLimit_eq_zero_of_sourceContract hH)
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
noncomputable section
@[simp] private theorem suzukiUpperSourceP_of_le_two {s : ℝ} (hs : s ≤ 2) :
    suzukiUpperSourceP s = suzukiLowerSieveAmplitude / s := by
  simp [suzukiUpperSourceP, hs]
private theorem suzukiUpperSourceP_of_two_lt {s : ℝ} (hs : 2 < s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s - suzukiContinuousLowerTail s := by
  rw [suzukiUpperSourceP]
  simp only [if_neg (not_le_of_gt hs), suzukiContinuousUpperFactor,
    suzukiContinuousLowerFactor, suzukiContinuousLowerTail]
  ring
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology Set MeasureTheory intervalIntegral
open scoped Interval
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
/-- On the closed series range the history-defined upper source agrees with
`2 + T⁺ - T⁻`.  The endpoint uses the already proved source-pairing consequence
`T⁻(2)=1`; this is exactly the boundary compatibility needed below. -/
private theorem suzukiUpperSourceP_eq_series
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [suzukiUpperSourceP_of_le_two (by norm_num),
      suzukiProposition118SourceTMinus_at_two_eq_one hH]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (2 : ℝ)) (by norm_num) (by norm_num)
    field_simp
    linarith
  · rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]
/-- On a post-threshold interval both shifted parity tails are integrable. -/
private theorem suzukiUpperSourceParity_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y ∧
      IntervalIntegrable (fun t => suzukiProposition118SourceTMinus (t - 1)) volume x y := by
  have hQ := suzukiProposition118SourceQ_shift_intervalIntegrable hH
    (by linarith : 2 ≤ x) hxy
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => suzukiLayer 1 2 n (t - 1)) (volume.restrict (Set.uIoc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    have hr := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    apply (hr.comp (continuousOn_id.sub continuousOn_const) ?_).congr
      (fun t _ => (KappaOneModel.layer_eq_suzukiLayer 2 n (t - 1)).symm)
    intro t ht
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    rw [Set.mem_uIoc] at ht
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2)))
    dsimp
    rcases ht with ht | ht <;> linarith
  have hpmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTPlus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
  have hmmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTMinus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * (k + 1)))
  constructor
  · apply hQ.mono_fun hpmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0,
      suzukiProposition118SourceQ, if_neg (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
  · apply hQ.mono_fun hmmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm0,
      suzukiProposition118SourceQ, if_neg (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
private theorem suzukiUpperSourceP_shift_intervalIntegrable_of_le_three
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  have hc : ContinuousOn
      (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1)) (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
  apply hc.intervalIntegrable.congr
  intro t ht
  rw [uIoc_of_le hxy] at ht
  change suzukiLowerSieveAmplitude / (t - 1) = suzukiUpperSourceP (t - 1)
  rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]
private theorem suzukiUpperSourceP_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  by_cases hy : y ≤ 3
  · exact suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hxy hy
  by_cases hx3 : 3 ≤ x
  · rcases suzukiUpperSourceParity_shift_intervalIntegrable hH hx3 hxy with ⟨hp, hm⟩
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume x y :=
      intervalIntegrable_const
    apply (hc.add hp).sub hm |>.congr
    intro t ht
    rw [uIoc_of_le hxy] at ht
    change 2 + suzukiProposition118SourceTPlus (t - 1) -
      suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
    rw [suzukiUpperSourceP_eq_series hH (by linarith [hx3, ht.1] : 2 ≤ t - 1)]
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    exact (suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl).trans
      (by
        rcases suzukiUpperSourceParity_shift_intervalIntegrable hH le_rfl h3y with ⟨hp, hm⟩
        apply (intervalIntegrable_const.add hp).sub hm |>.congr
        intro t ht
        rw [uIoc_of_le h3y] at ht
        change 2 + suzukiProposition118SourceTPlus (t - 1) -
          suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
        rw [suzukiUpperSourceP_eq_series hH (by linarith [ht.1] : 2 ≤ t - 1)])
private theorem suzukiUpperSourceP_weighted_sub_of_le_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hminus := suzukiProposition118SourceTMinus_weighted_sub hH hx hxy
  have hplusInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    have hc : ContinuousOn
        (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1) - 1) (Set.uIcc x y) := by
      apply (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_).sub
        continuousOn_const
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
    apply hc.intervalIntegrable.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        (y - x) + ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    have hone : (∫ _t in x..y, (1 : ℝ)) = y - x := by simp
    rw [← hone, ← intervalIntegral.integral_add intervalIntegrable_const hplusInt]
    apply intervalIntegral.integral_congr_ae
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hweighted (s : ℝ) (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
      s * suzukiUpperSourceP s =
        suzukiLowerSieveAmplitude + s -
          s * suzukiProposition118SourceTMinus s := by
    rw [suzukiUpperSourceP_eq_series hH hs2]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (by linarith : 1 < s) hs3
    linarith
  rw [hweighted y (hx.trans hxy) hy, hweighted x hx (hxy.trans hy), hIntegral]
  linarith
private theorem suzukiUpperSourceP_weighted_sub_of_three_le
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hp := suzukiProposition118SourceTPlus_weighted_sub hH hx hxy
  have hm := suzukiProposition118SourceTMinus_weighted_sub hH (by linarith : 2 ≤ x) hxy
  rcases suzukiUpperSourceParity_shift_intervalIntegrable hH hx hxy with ⟨hpint, hmint⟩
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        2 * (y - x) +
          (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
          ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
    have htwo : (∫ _t in x..y, (2 : ℝ)) = 2 * (y - x) := by simp; ring
    calc
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
          ∫ t in x..y, (2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hxy] at ht
        change suzukiUpperSourceP (t - 1) =
          2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)
        rw [suzukiUpperSourceP_eq_series hH
          (by linarith [hx, ht.1] : 2 ≤ t - 1)]
      _ = (∫ _t in x..y, (2 : ℝ)) +
            (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
            ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hpint) hmint,
          intervalIntegral.integral_add intervalIntegrable_const hpint]
      _ = _ := by rw [htwo]
  rw [suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ y),
    suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ x), hIntegral]
  linarith
end MathlibNt.SieveTheory
end

open MathlibNt
open MathlibNt.SieveTheory
open Filter Topology Set MeasureTheory intervalIntegral
open scoped Interval
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourceP_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  by_cases hy : y ≤ 3
  · exact suzukiUpperSourceP_weighted_sub_of_le_three hH hx hxy hy
  by_cases hx3 : 3 ≤ x
  · exact suzukiUpperSourceP_weighted_sub_of_three_le hH hx3 hxy
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    have hlo := suzukiUpperSourceP_weighted_sub_of_le_three hH hx hx3' le_rfl
    have hhi := suzukiUpperSourceP_weighted_sub_of_three_le hH le_rfl h3y
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl)
      (suzukiUpperSourceP_shift_intervalIntegrable hH (by norm_num) h3y)
    linarith
