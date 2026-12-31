/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.suzukiUpperSourcePairing_eq_two_of_sourceContract`, Prove2Me theorem 565e3ee2-9311-5813-a299-2b54f66b1b83
  https://prove2.me/theorems/565e3ee2-9311-5813-a299-2b54f66b1b83
Submission 6e2a1a2d-87ad-4dd4-8170-05ef0bbd99c7 by bm,
  submitted 2026-12-23 07:49 UTC, accepted 2026-12-23 07:50 UTC.
Statement by bm, published 2026-12-23 07:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:50 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourcePairing_eq_two_of_sourceContract`;
  60 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiContinuousLow_f7587c37abe1
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiEvenSourceLayerRealLimit
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteSourceLayerEvenLimit
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132Finit_865b865fc5ab
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma147LowerFiniteFactor
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLowerSieveFac_21cdcad336ec
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLowerSieveFac_c50bafb2a0ab
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_f93f98db51d0
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiStandardUpperAdjoint
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiStandardUpper_c4c48123db8c
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiUpperSourcePa_accdf68fd07b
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
import Theorems.Thm_MathlibNt_SieveTheory_lemma132_finiteLayerHatUniform_slack
import Theorems.Thm_MathlibNt_SieveTheory_suzukiUpperSourceP_integralDDE_of_sourceContract
import Theorems.Thm_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract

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
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open KappaOneModel
noncomputable section
/-- Finite parity step identity: increasing the source cutoff by two preserves
its parity and adds exactly the new terminal source layer. -/
private theorem finiteSourceLayer_add_two (β : ℝ) (N : ℕ) (s : ℝ) :
    finiteSourceLayer 1 β (N + 2) s =
      finiteSourceLayer 1 β N s + suzukiLayer 1 β (N + 2) s := by
  unfold finiteSourceLayer
  have hpar : (N + 2) % 2 = N % 2 := by omega
  rw [hpar]
  rw [show N + 2 = (N + 1) + 1 by omega]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have hskip : (N + 1) % 2 ≠ N % 2 := by omega
  have htake : (N + 1 + 1) % 2 = N % 2 := by omega
  simp only [hskip, htake, if_false, if_true, add_zero]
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
end ErrorSign
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- At depth `2*m`, the continuous source layer is exactly the first `m` even
Suzuki layers.  This is the finite normalization preceding the `N → ∞`,
`N ≡ 0 (mod 2)` passage in Suzuki (14.29). -/
private theorem finiteSourceLayer_two_mul_eq_sum_evenLayers (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m) s =
      ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * (k + 1)) s := by
  classical
  have hcarrier :
      (Finset.Icc 1 (2 * m)).filter (fun n => n % 2 = 0) =
        (Finset.range m).image (fun k => 2 * (k + 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hnEven⟩
      refine ⟨n / 2 - 1, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      constructor <;> omega
  unfold finiteSourceLayer
  rw [Nat.even_iff.mp (even_two_mul m)]
  rw [← Finset.sum_filter]
  rw [hcarrier, Finset.sum_image]
  intro a ha b hb hab
  change 2 * (a + 1) = 2 * (b + 1) at hab
  omega
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators ENNReal
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
/-- The explicit even partial sum is exactly the finite source layer at depth
`2*m`. -/
private theorem suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer (m : ℕ) (s : ℝ) :
    suzukiEvenSourceLowerPartialSum m s = finiteSourceLayer 1 2 (2 * m) s := by
  exact (finiteSourceLayer_two_mul_eq_sum_evenLayers m s).symm
/-- Every even layer is nonnegative on the lower parity domain `s ≥ 2`. -/
private theorem suzukiLayer_one_two_even_nonneg {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * (k + 1)) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne,
    SuzukiFiniteContinuousLayers.KappaOneModel.parityDomain, hs]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators ENNReal
open Finset Filter Topology Set
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
/-- The production all-depth comparison supplies a single bound for every even
partial sum at a fixed lower-parity coordinate. -/
private theorem suzukiEvenSourceLowerPartialSum_bounded_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiEvenSourceLowerPartialSum m s ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * s * H.T .minus s, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiEvenSourceLowerPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (le_trans (by norm_num) hs))
        (le_of_lt (hH.positive .minus s (by linarith)))
  | succ m =>
      have hEven : Even (2 * (m + 1)) := even_two_mul (m + 1)
      have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * (m + 1)) := by
        simp [KappaOneModel.parityDomain, Nat.even_iff.mp hEven, hs]
      have hbound := hall (2 * (m + 1)) s (by omega) hdom
      rw [ErrorSign.ofDepth_of_even hEven] at hbound
      rw [suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer]
      have hspos : 0 < s := by linarith
      apply le_of_mul_le_mul_left _ hspos
      calc
        s * finiteSourceLayer 1 2 (2 * (m + 1)) s ≤
            C * s ^ 2 * H.T .minus s := hbound
        _ = s * (C * s * H.T .minus s) := by ring
/-- The actual even lower-layer sequence is summable; the majorization is
produced by the production all-depth source/hat theorem, rather than accepted as
an abstract `Summable` premise. -/
private theorem summable_suzukiLayer_one_two_even_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * (k + 1)) s) := by
  obtain ⟨B, hB⟩ :=
    suzukiEvenSourceLowerPartialSum_bounded_of_sourceContract hH hs
  apply summable_of_sum_range_le (fun k => suzukiLayer_one_two_even_nonneg hs k)
  intro m
  simpa [suzukiEvenSourceLowerPartialSum] using hB m
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset Filter Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
/-- Adding one term to the odd source partial sum. -/
private theorem suzukiOddSourceUpperPartialSum_succ (m : ℕ) (s : ℝ) :
    suzukiOddSourceUpperPartialSum (m + 1) s =
      suzukiOddSourceUpperPartialSum m s + suzukiLayer 1 2 (2 * m + 1) s := by
  unfold suzukiOddSourceUpperPartialSum
  rw [Finset.sum_range_succ]
/-- The odd source layer at depth `2m+1` is exactly the first `m+1` odd
continuous layers. -/
private theorem finiteSourceLayer_two_mul_add_one_eq_oddPartialSum
    (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m + 1) s =
      suzukiOddSourceUpperPartialSum (m + 1) s := by
  induction m with
  | zero =>
      simp [finiteSourceLayer, suzukiOddSourceUpperPartialSum]
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        finiteSourceLayer_add_two, ih]
      rw [suzukiOddSourceUpperPartialSum_succ (m + 1)]
      congr 1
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
/-- Every odd source layer is nonnegative on its exact source domain `s > 1`. -/
private theorem suzukiLayer_one_two_odd_nonneg {s : ℝ} (hs : 1 < s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * k + 1) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain]
  linarith
/-- The production all-depth comparison gives one bound for all odd source
partial sums at every fixed point of the exact odd domain. -/
private theorem suzukiOddSourceUpperPartialSum_bounded_of_sourceContract_at
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiOddSourceUpperPartialSum m s ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * s * H.T .plus s, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiOddSourceUpperPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (le_of_lt (by linarith : 0 < s)))
        (le_of_lt (hH.positive .plus s (by linarith)))
  | succ m =>
      have hOdd : Odd (2 * m + 1) := Nat.odd_iff.mpr (by omega)
      have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
        simp [KappaOneModel.parityDomain]
        linarith
      have hbound := hall (2 * m + 1) s (by omega) hdom
      rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
      apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
      rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
      calc
        s * finiteSourceLayer 1 2 (2 * m + 1) s ≤
            C * s ^ 2 * H.T .plus s := hbound
        _ = s * (C * s * H.T .plus s) := by ring
/-- Real summability of the actual odd source series throughout `I⁺=(1,∞)`. -/
private theorem summable_suzukiProposition118SourceTPlus_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * k + 1) s) := by
  obtain ⟨B, hB⟩ :=
    suzukiOddSourceUpperPartialSum_bounded_of_sourceContract_at hH hs
  apply summable_of_sum_range_le (fun k => suzukiLayer_one_two_odd_nonneg hs k)
  intro m
  simpa [suzukiOddSourceUpperPartialSum] using hB m
/-- Real summability of the actual even source series throughout `I⁻=[2,∞)`. -/
private theorem summable_suzukiProposition118SourceTMinus_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * (k + 1)) s) :=
  summable_suzukiLayer_one_two_even_of_sourceContract hH hs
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
set_option maxHeartbeats 800000
/-- The finite-depth source/hat comparison survives the two parity `tsum`
limits.  This is domination, not an identification of source and hat layers. -/
private theorem suzukiProposition118SourceParitySeries_le_hat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
      suzukiProposition118SourceTPlus s ≤ C * s * H.T .plus s ∧
      suzukiProposition118SourceTMinus s ≤ C * s * H.T .minus s := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C, le_trans (by norm_num) hC, ?_⟩
  intro s hs
  have hspos : 0 < s := by linarith
  constructor
  · have hpartial : ∀ m : ℕ,
        suzukiOddSourceUpperPartialSum m s ≤ C * s * H.T .plus s := by
      intro m
      cases m with
      | zero =>
          simp [suzukiOddSourceUpperPartialSum]
          exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hspos.le)
            (hH.positive .plus s hspos).le
      | succ m =>
          have hOdd : Odd (2 * m + 1) := Nat.odd_iff.mpr (by omega)
          have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
            simp [KappaOneModel.parityDomain]
            linarith
          have hbound := hall (2 * m + 1) s (by omega) hdom
          rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
          apply le_of_mul_le_mul_left _ hspos
          rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
          calc
            s * finiteSourceLayer 1 2 (2 * m + 1) s ≤
                C * s ^ 2 * H.T .plus s := hbound
            _ = s * (C * s * H.T .plus s) := by ring
    have hlim :=
      (summable_suzukiProposition118SourceTPlus_of_sourceContract hH
        (by linarith : 1 < s)).hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim (by
      intro m
      simpa [suzukiProposition118SourceTPlus, suzukiOddSourceUpperPartialSum] using
        hpartial m)
  · have hpartial : ∀ m : ℕ,
        suzukiEvenSourceLowerPartialSum m s ≤ C * s * H.T .minus s := by
      intro m
      cases m with
      | zero =>
          simp [suzukiEvenSourceLowerPartialSum]
          exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hspos.le)
            (hH.positive .minus s hspos).le
      | succ m =>
          have hEven : Even (2 * (m + 1)) := even_two_mul (m + 1)
          have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * (m + 1)) := by
            simp [KappaOneModel.parityDomain, Nat.even_iff.mp hEven, hs]
          have hbound := hall (2 * (m + 1)) s (by omega) hdom
          rw [ErrorSign.ofDepth_of_even hEven] at hbound
          rw [suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer]
          apply le_of_mul_le_mul_left _ hspos
          calc
            s * finiteSourceLayer 1 2 (2 * (m + 1)) s ≤
                C * s ^ 2 * H.T .minus s := hbound
            _ = s * (C * s * H.T .minus s) := by ring
    have hlim :=
      (summable_suzukiProposition118SourceTMinus_of_sourceContract hH hs).hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim (by
      intro m
      simpa [suzukiProposition118SourceTMinus, suzukiEvenSourceLowerPartialSum] using
        hpartial m)
/-- On its series range, the genuine source `Q=T⁺+T⁻` is nonnegative and is
bounded by the sum of the two Section-13 hat majorants. -/
private theorem suzukiProposition118SourceQ_nonneg_and_le_hat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
      0 ≤ suzukiProposition118SourceQ s ∧
      suzukiProposition118SourceQ s ≤ C * s * (H.T .plus s + H.T .minus s) := by
  obtain ⟨C, hC, hseries⟩ := suzukiProposition118SourceParitySeries_le_hat hH
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hs1 : 1 < s := by linarith
  have hplus0 : 0 ≤ suzukiProposition118SourceTPlus s :=
    tsum_nonneg (suzukiLayer_one_two_odd_nonneg hs1)
  have hminus0 : 0 ≤ suzukiProposition118SourceTMinus s :=
    tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)
  rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr hs)]
  refine ⟨add_nonneg hplus0 hminus0, ?_⟩
  rcases hseries s hs with ⟨hp, hm⟩
  calc
    suzukiProposition118SourceTPlus s + suzukiProposition118SourceTMinus s ≤
        C * s * H.T .plus s + C * s * H.T .minus s := add_le_add hp hm
    _ = C * s * (H.T .plus s + H.T .minus s) := by ring
/-- Quantitative eventual decay of the genuine source.  The extra factor `s`
comes from the finite source/hat comparison and is retained explicitly. -/
private theorem suzukiProposition118SourceQ_eventually_le_mul_exp
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceQ s ∧
      suzukiProposition118SourceQ s ≤ D * s * Real.exp (-s) := by
  obtain ⟨C, hC, hQ⟩ := suzukiProposition118SourceQ_nonneg_and_le_hat hH
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨C * (Cp + Cm), mul_nonneg hC (add_nonneg hCp hCm), ?_⟩
  filter_upwards [hp, hm, eventually_ge_atTop (2 : ℝ)] with s hps hms hs
  have hs0 : 0 ≤ s := by linarith
  have hTp0 := (hH.positive .plus s (by linarith : 0 < s)).le
  have hTm0 := (hH.positive .minus s (by linarith : 0 < s)).le
  have hsum : H.T .plus s + H.T .minus s ≤ (Cp + Cm) * Real.exp (-s) := by
    rw [← abs_of_nonneg hTp0, ← abs_of_nonneg hTm0]
    linarith
  rcases hQ s hs with ⟨hQ0, hQle⟩
  refine ⟨hQ0, hQle.trans ?_⟩
  calc
    C * s * (H.T .plus s + H.T .minus s) ≤
        C * s * ((Cp + Cm) * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hs0)
    _ = (C * (Cp + Cm)) * s * Real.exp (-s) := by ring
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
noncomputable section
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
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
@[simp] private theorem suzukiEinKernel_zero : suzukiEinKernel 0 = 1 := by
  simp [suzukiEinKernel]
private theorem suzukiEinKernel_of_ne {x : ℝ} (hx : x ≠ 0) :
    suzukiEinKernel x = (1 - Real.exp (-x)) / x := by
  simp [suzukiEinKernel, hx]
/-- The apparent singularity in Suzuki's `Ein` kernel is removable. -/
private theorem continuous_suzukiEinKernel : Continuous suzukiEinKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hderiv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
      simpa using ((hasDerivAt_neg' (0 : ℝ)).exp.const_sub 1)
    simpa [suzukiEinKernel] using hderiv.continuousAt_div
  · rw [suzukiEinKernel, continuousAt_update_of_ne hx]
    fun_prop
/-- Away from the removable point, multiplying the `Ein` kernel by its
argument recovers `1-exp(-x)`. -/
private theorem mul_suzukiEinKernel {x : ℝ} (hx : x ≠ 0) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rw [suzukiEinKernel_of_ne hx]
  field_simp
private theorem mul_suzukiEinKernel_all (x : ℝ) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_suzukiEinKernel hx
/-- The removable kernel is nonnegative on the positive half-line. -/
private theorem suzukiEinKernel_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ suzukiEinKernel x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [suzukiEinKernel_of_ne hx0]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hx
private theorem suzukiEin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ suzukiEin x := by
  unfold suzukiEin
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact suzukiEinKernel_nonneg ht.1
/-- A local calculus package sufficient for all source-faithful downstream
arguments.  Continuity is separated because it is exactly the removable
singularity lemma, independent of the later improper integral. -/
private theorem hasDerivAt_suzukiEin
    {x : ℝ} :
    HasDerivAt suzukiEin (suzukiEinKernel x) x := by
  unfold suzukiEin
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_suzukiEinKernel.intervalIntegrable 0 x)
    (continuous_suzukiEinKernel.stronglyMeasurableAtFilter
      (μ := volume) (l := 𝓝 x)) continuous_suzukiEinKernel.continuousAt
private theorem continuous_suzukiEin : Continuous suzukiEin := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_suzukiEin (x := x)).continuousAt
/-- The source integral defining `r_{1,-1}` is genuinely integrable for every
positive Laplace parameter. -/
private theorem integrableOn_standardUpperAdjoint_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hscale : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u)) 0 hs).mpr (by simpa using hbase)
  apply MeasureTheory.Integrable.mono hscale
  · have hlinear : Continuous (fun x : ℝ => -s * x) :=
      continuous_const.mul continuous_id
    have hcont : Continuous (fun x : ℝ =>
        Real.exp (-s * x - suzukiEin x)) :=
      Real.continuous_exp.comp (hlinear.sub continuous_suzukiEin)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    linarith
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
/-- The elementary first exponential moment is integrable on the positive
half-line. -/
private theorem integrableOn_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(s * x))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num))
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * (s * x)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u) 0 hs).mpr (by simpa using hgamma)
  have h := hscaled.const_mul s⁻¹
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  field_simp [hs.ne']
/-- A first exponential moment remains integrable after inserting Suzuki's
nonnegative `Ein` weight. -/
private theorem integrableOn_standardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  apply MeasureTheory.Integrable.mono (integrableOn_mul_exp_neg hs)
  · apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change |x * Real.exp (-s * x - suzukiEin x)| ≤ |x * Real.exp (-(s * x))|
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    exact (by
      have hEin := suzukiEin_nonneg (le_of_lt hx)
      linarith)
/-- Differentiation under the defining improper integral, proved by a local
integrable majorant. -/
private theorem hasDerivAt_suzukiStandardUpperAdjoint_integral {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s := by
  let F : ℝ → ℝ → ℝ := fun u x => Real.exp (-u * x - suzukiEin x)
  let F' : ℝ → ℝ → ℝ := fun u x => -x * Real.exp (-u * x - suzukiEin x)
  let bound : ℝ → ℝ := fun x => x * Real.exp (-(s / 2) * x)
  have hs2 : 0 < s / 2 := by positivity
  have hbound : IntegrableOn bound (Ioi 0) := by
    dsimp only [bound]
    convert integrableOn_mul_exp_neg hs2 using 1
    ext x
    congr 2
    ring
  have hnhds : Ici (s / 2) ∈ 𝓝 s := by
    exact mem_of_superset (Ioi_mem_nhds (by linarith : s / 2 < s)) Ioi_subset_Ici_self
  have hmeas : ∀ᶠ u in 𝓝 s,
      AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    filter_upwards with u
    dsimp only [F]
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => Real.exp (-u * x - suzukiEin x)) :=
      Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    exact hc.aestronglyMeasurable
  have hint : Integrable (F s) (volume.restrict (Ioi 0)) := by
    exact integrableOn_standardUpperAdjoint_integrand hs
  have hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) := by
    dsimp only [F']
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => -x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_neg.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  have hderiv : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x
    intro u hu
    dsimp only [F, F']
    have hd := (((hasDerivAt_id u).mul_const x).neg.sub_const (suzukiEin x)).exp
    have hd' : HasDerivAt (fun v : ℝ => Real.exp (-v * x - suzukiEin x))
        (Real.exp (-u * x - suzukiEin x) * (-x)) u := by
      simpa only [Pi.neg_apply, id_eq, one_mul, neg_mul] using hd
    exact hd'.congr_deriv (by ring)
  have hmajor : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro u hu
    change |-x * Real.exp (-u * x - suzukiEin x)| ≤
      x * Real.exp (-(s / 2) * x)
    rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    calc
      -u * x - suzukiEin x ≤ -u * x := by linarith
      _ ≤ -(s / 2) * x := mul_le_mul_of_nonneg_right (neg_le_neg hu) hx.le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (bound := bound) hnhds hmeas hint hF'meas hmajor hbound hderiv).2
  change HasDerivAt (fun u : ℝ =>
    ∫ x : ℝ in Ioi 0, Real.exp (-u * x - suzukiEin x))
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s
  simpa only [F, F'] using h
/-- The exact derivative before identifying the first moment with a delayed
value. -/
private theorem hasDerivAt_suzukiStandardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-(∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x))) s := by
  convert hasDerivAt_suzukiStandardUpperAdjoint_integral hs using 1
  rw [← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring
/-- The finite-interval integration-by-parts identity producing the delay. -/
private theorem hasDerivAt_mul_standardUpperAdjoint_integrand (s x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-s * y - suzukiEin y))
      (Real.exp (-(s + 1) * x - suzukiEin x) -
        s * (x * Real.exp (-s * x - suzukiEin x))) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-s * y - suzukiEin y))
      (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) x := by
    simpa using ((((hasDerivAt_const x s).mul (hasDerivAt_id x)).neg.sub hEin).exp)
  have hprod := (hasDerivAt_id x).mul hexp
  apply hprod.congr_deriv
  change 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) = _
  rw [show 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) =
      -s * (x * Real.exp (-s * x - suzukiEin x)) +
        Real.exp (-s * x - suzukiEin x) * (1 - x * suzukiEinKernel x) by ring,
    mul_suzukiEinKernel_all]
  rw [show Real.exp (-s * x - suzukiEin x) * (1 - (1 - Real.exp (-x))) =
      Real.exp (-s * x - suzukiEin x) * Real.exp (-x) by ring,
    ← Real.exp_add]
  have hexponents : -s * x - suzukiEin x + -x = -(s + 1) * x - suzukiEin x := by ring
  rw [hexponents]
  ring
/-- The `x`-moment of the defining kernel is exactly the shifted adjoint divided
by the Laplace parameter. -/
private theorem standardUpperAdjoint_moment_identity {s : ℝ} (hs : 0 < s) :
    s * (∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x)) =
      suzukiStandardUpperAdjoint (s + 1) := by
  let m : ℝ → ℝ := fun x => x * Real.exp (-s * x - suzukiEin x)
  let q : ℝ → ℝ := fun x => Real.exp (-(s + 1) * x - suzukiEin x)
  have hmint : IntegrableOn m (Ioi 0) := by
    simpa only [m] using integrableOn_standardUpperAdjoint_moment hs
  have hqint : IntegrableOn q (Ioi 0) := by
    have hs1 : 0 < s + 1 := by linarith
    simpa only [q] using integrableOn_standardUpperAdjoint_integrand hs1
  have hfinite (R : ℝ) (hR : 0 ≤ R) :
      s * (∫ x in Ioc (0 : ℝ) R, m x) =
        (∫ x in Ioc (0 : ℝ) R, q x) -
          R * Real.exp (-s * R - suzukiEin R) := by
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ =>
        y * Real.exp (-s * y - suzukiEin y)) (q x - s * m x) x := by
      simpa only [q, m] using hasDerivAt_mul_standardUpperAdjoint_integrand s x
    have hcontq : Continuous q := by
      dsimp only [q]
      exact Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    have hcontm : Continuous m := by
      dsimp only [m]
      exact continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    have hftc : (∫ x in (0 : ℝ)..R, (q x - s * m x)) =
        R * Real.exp (-s * R - suzukiEin R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)]
      · simp [suzukiEin]
      · exact (hcontq.sub (continuous_const.mul hcontm)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_sub (hcontq.intervalIntegrable 0 R)
        ((hcontm.const_mul s).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    rw [← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le hR]
    linarith
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro a b hab x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hab)⟩
  have hm_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), m x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), m x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := m) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hmint)
    simpa only [hunion] using h
  have hq_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), q x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), q x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := q) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hqint)
    simpa only [hunion] using h
  have hexp_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(s * (n : ℝ))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    have h' := h.const_mul s⁻¹
    convert h' using 1
    · funext n
      simp only [Function.comp_apply, pow_one]
      field_simp [hs.ne']
    · simp
  have hboundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-s * (n : ℝ) - suzukiEin (n : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      positivity
    · intro n
      have hEin : 0 ≤ suzukiEin (n : ℝ) := suzukiEin_nonneg (Nat.cast_nonneg n)
      have hle : -s * (n : ℝ) - suzukiEin (n : ℝ) ≤ -(s * (n : ℝ)) := by
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg n)
    · simpa only [neg_mul] using hexp_lim
  have hl := hm_lim.const_mul s
  have hr := hq_lim.sub hboundary
  change s * (∫ x in Ioi (0 : ℝ), m x) = ∫ x in Ioi (0 : ℝ), q x
  apply tendsto_nhds_unique hl
  have hr' := hr.congr' (by
    filter_upwards with n
    exact (hfinite n (Nat.cast_nonneg n)).symm)
  simpa only [sub_zero] using hr'
/-- Suzuki's standard upper adjoint satisfies its adjoint differential--delay
equation on the positive half-line. -/
private theorem suzukiStandardUpperAdjoint_hasDerivAt_dde {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s := by
  have h := hasDerivAt_suzukiStandardUpperAdjoint_moment hs
  apply h.congr_deriv
  have hm := standardUpperAdjoint_moment_identity hs
  rw [neg_div]
  congr 1
  exact (eq_div_iff hs.ne').2 (by simpa [mul_comm] using hm)
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
/-- Suzuki's genuine Laplace-integral standard upper adjoint has the elementary
scaled tail `s * p(s) → 1`. -/
private theorem suzukiStandardUpperAdjoint_scaledTail :
    SuzukiStandardUpperAdjointScaledTail := by
  change Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)
  let F : ℝ → ℝ → ℝ := fun s u => Real.exp (-u - suzukiEin (u / s))
  let bound : ℝ → ℝ := fun u => Real.exp (-u)
  have hbound : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0)
    exact integrableOn_exp_neg_Ioi 0
  have hmeas : ∀ᶠ s : ℝ in atTop,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with s
    apply AEStronglyMeasurable.restrict
    dsimp only [F]
    exact (Real.continuous_exp.comp
      (continuous_neg.sub (continuous_suzukiEin.comp
        (continuous_id.div_const s)))).aestronglyMeasurable
  have hdom : ∀ᶠ s : ℝ in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F s u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin : 0 ≤ suzukiEin (u / s) :=
      suzukiEin_nonneg (div_nonneg (le_of_lt hu) hs.le)
    linarith
  have hpoint : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun s : ℝ => F s u) atTop (nhds (bound u)) := by
    filter_upwards with u
    have hdiv : Tendsto (fun s : ℝ => u / s) atTop (nhds 0) :=
      tendsto_id.const_div_atTop u
    have hEin : Tendsto (fun s : ℝ => suzukiEin (u / s)) atTop
        (nhds (suzukiEin 0)) :=
      continuous_suzukiEin.continuousAt.tendsto.comp hdiv
    have hneg_u : Tendsto (fun _ : ℝ => -u) atTop (nhds (-u)) :=
      tendsto_const_nhds
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hneg_u.sub hEin)
    change Tendsto (fun s : ℝ => Real.exp (-u - suzukiEin (u / s))) atTop
      (nhds (Real.exp (-u - suzukiEin 0))) at hexp
    simpa only [F, bound, suzukiEin, intervalIntegral.integral_same, sub_zero] using hexp
  have hint : Tendsto (fun s : ℝ => ∫ u : ℝ in Ioi 0, F s u)
      atTop (nhds (∫ u : ℝ in Ioi 0, bound u)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound hpoint
  have hchange : ∀ᶠ s : ℝ in atTop,
      s * suzukiStandardUpperAdjoint s = ∫ u : ℝ in Ioi 0, F s u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hcomp := integral_comp_mul_left_Ioi (F s) 0 hs
    have hfun : (fun x : ℝ => F s (s * x)) =
        (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) := by
      funext x
      dsimp only [F]
      congr 2
      · ring
      · rw [mul_div_cancel_left₀ x hs.ne']
    rw [hfun] at hcomp
    rw [suzukiStandardUpperAdjoint, hcomp]
    simp only [mul_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have htail := hint.congr' (Filter.EventuallyEq.symm hchange)
  simpa only [bound, integral_exp_neg_Ioi_zero] using htail
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
/-- Pairing conservation from a forward integral DDE.  The one-sided derivative
at `2` is extracted from the integral equation, so no derivative of `P` is
assumed at the switching point. -/
private theorem upperSourcePairing_eq_of_integralDDE
    {P p : ℝ → ℝ}
    (hP : ContinuousOn P (Ici (1 : ℝ)))
    (hDDE : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * P b - a * P a = ∫ t in a..b, P (t - 1))
    (hp : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (-p (s + 1) / s) s)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    upperSourcePairingFor P p y = upperSourcePairingFor P p x := by
  let F : ℝ → ℝ := fun s => s * P s
  let g : ℝ → ℝ := fun t => p (t + 1) * P t
  let G : ℝ → ℝ := fun u => ∫ t in (1 : ℝ)..u, g t
  have hP_Icc (a b : ℝ) (ha : 1 ≤ a) : ContinuousOn P (Icc a b) :=
    hP.mono (fun t ht => ha.trans ht.1)
  have hpOn : ContinuousOn p (Ici (2 : ℝ)) := by
    intro s hs
    exact (hp s hs).continuousAt.continuousWithinAt
  have hgOn : ContinuousOn g (Ici (1 : ℝ)) := by
    apply ContinuousOn.mul
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        simp only [mem_Ici] at ht ⊢
        linarith)
    · exact hP
  have hF_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt F (P (z - 1)) (Ici z) z := by
    have hshift : ContinuousWithinAt (fun t => P (t - 1)) (Ioi z) z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (Ici z) :=
        hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ici] at ht ⊢
          linarith)
      exact (hc z (by simp)).mono Ioi_subset_Ici_self
    have hint : IntervalIntegrable (fun t => P (t - 1)) volume z z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (uIcc z z) := by
        apply hP.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        simp only [uIcc_self, mem_singleton_iff] at ht
        subst t
        simp only [Pi.sub_apply, id_eq, mem_Ici]
        linarith
      exact hc.intervalIntegrable
    have hInt : HasDerivWithinAt
        (fun u => ∫ t in z..u, P (t - 1)) (P (z - 1)) (Ici z) z :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ioi] at ht
          simp only [Pi.sub_apply, id_eq, mem_Ici]
          linarith)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi z)
        hshift
    have hmodel := (hasDerivWithinAt_const (x := z) (c := F z) (s := Ici z)).add hInt
    rw [zero_add] at hmodel
    apply hmodel.congr
    · intro u hu
      have hd := hDDE z u hz hu
      dsimp only [F]
      change u * P u = z * P z + ∫ t in z..u, P (t - 1)
      rw [← hd]
      ring
    · simp
  have hG_right (z : ℝ) (hz : 1 ≤ z) :
      HasDerivWithinAt G (g z) (Ici z) z := by
    have hgz : ContinuousOn g (Ici z) := hgOn.mono (by
      intro t ht
      simp only [mem_Ici] at ht ⊢
      linarith)
    have hint : IntervalIntegrable g volume 1 z :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le hz] at ht
        exact ht.1)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hgz.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi z)
      ((hgz z (by simp)).mono Ioi_subset_Ici_self)
  have hwindow_eq (s : ℝ) (hs2 : 2 ≤ s) :
      G s - G (s - 1) = ∫ t in (s - 1)..s, g t := by
    dsimp only [G]
    have h1 : IntervalIntegrable g volume 1 (s - 1) :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith [hs2] : (1 : ℝ) ≤ s - 1)] at ht
        exact ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable g volume (s - 1) s :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
        exact (show (1 : ℝ) ≤ t by linarith [hs2, ht.1]))).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hpair_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt (upperSourcePairingFor P p) 0 (Ici z) z := by
    have hpz : HasDerivWithinAt p (-p (z + 1) / z) (Ici z) z :=
      (hp z hz).hasDerivWithinAt
    have hfirst := hpz.mul (hF_right z hz)
    have hGz := hG_right z (by linarith)
    have hshift : HasDerivWithinAt (fun s : ℝ => s - 1) 1 (Ici z) z :=
      (hasDerivAt_id z).sub_const 1 |>.hasDerivWithinAt
    have hGshift0 := (hG_right (z - 1) (by linarith)).comp z hshift (by
      intro s hs
      simp only [mem_Ici] at hs ⊢
      linarith)
    rw [mul_one] at hGshift0
    change HasDerivWithinAt (fun s => G (s - 1)) (g (z - 1)) (Ici z) z at hGshift0
    have hwindow := hGz.sub hGshift0
    have hwindow' := hwindow.congr
      (fun s hs => (hwindow_eq s (hz.trans hs)).symm) (hwindow_eq z hz).symm
    have hraw := hfirst.add hwindow'
    have hz0 : z ≠ 0 := by linarith
    have hzero :
        (-p (z + 1) / z) * F z + p z * P (z - 1) +
          (g z - g (z - 1)) = 0 := by
      dsimp only [F, g]
      field_simp
      ring
    have hout := hraw.congr_deriv hzero
    apply hout.congr
    · intro s hs
      unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    · unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
  have hpair_cont : ContinuousOn (upperSourcePairingFor P p) (Icc x y) := by
    have hpI : ContinuousOn p (Icc x y) := hpOn.mono (by
      intro s hs
      exact hx.trans hs.1)
    have hPI : ContinuousOn P (Icc x y) := hP_Icc x y (by linarith)
    have hfirst : ContinuousOn (fun s => p s * (s * P s)) (Icc x y) :=
      hpI.mul (continuousOn_id.mul hPI)
    have hGI : ContinuousOn G (Icc (1 : ℝ) y) := by
      have hint : IntervalIntegrable g volume 1 y :=
        (hgOn.mono (by
          intro t ht
          rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ y)] at ht
          exact ht.1)).intervalIntegrable
      simpa only [G, uIcc_of_le (show (1 : ℝ) ≤ y by linarith)] using
        (intervalIntegral.continuousOn_primitive_interval'
          (a := (1 : ℝ)) (b₁ := (1 : ℝ)) (b₂ := y) hint left_mem_uIcc)
    have hGs : ContinuousOn G (Icc x y) := hGI.mono (by
      intro s hs
      exact ⟨by linarith [hx, hs.1], hs.2⟩)
    have hGshift : ContinuousOn (fun s => G (s - 1)) (Icc x y) :=
      hGI.comp (continuousOn_id.sub continuousOn_const) (by
        intro s hs
        exact ⟨by linarith [hx, hs.1], by linarith [hs.2]⟩)
    have hsum := hfirst.add (hGs.sub hGshift)
    apply hsum.congr
    intro s hs
    have hs2 : 2 ≤ s := hx.trans hs.1
    unfold upperSourcePairingFor
    rw [show s * p s * P s = p s * (s * P s) by ring]
    change p s * (s * P s) + (∫ t in (s - 1)..s, g t) =
      p s * (s * P s) + (G s - G (s - 1))
    rw [hwindow_eq s hs2]
  have hconst := constant_of_has_deriv_right_zero hpair_cont (fun z hz =>
    hpair_right z (hx.trans hz.1))
  exact hconst y ⟨hxy, le_rfl⟩
@[simp] private theorem upperSourcePairingFor_actual (p : ℝ → ℝ) (s : ℝ) :
    upperSourcePairingFor suzukiUpperSourceP p s =
      suzukiUpperSourcePairing p s := rfl
/-- Production conservation theorem for the genuine upper source and genuine
standard adjoint. -/
private theorem suzukiUpperSourcePairing_eq_of_productionDDE
    (hP : SuzukiUpperSourcePIntegralDDE)
    (hp : SuzukiStandardUpperAdjointDDE)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint y =
      suzukiUpperSourcePairing suzukiStandardUpperAdjoint x := by
  rcases hP with ⟨hcont, hDDE⟩
  simpa only [upperSourcePairingFor_actual] using
    upperSourcePairing_eq_of_integralDDE hcont hDDE hp hx hxy
/-- The upper pairing tends to `2` from the genuine source tail, the elementary
scaled Laplace tail, and the residual unit-window estimate. -/
private theorem tendsto_suzukiUpperSourcePairing_two
    (hP : SuzukiUpperSourcePTail)
    (hp : SuzukiStandardUpperAdjointScaledTail)
    (hwindow : SuzukiUpperSourcePairingWindowTail) :
    Tendsto (suzukiUpperSourcePairing suzukiStandardUpperAdjoint)
      atTop (nhds 2) := by
  have hfirst : Tendsto (fun s : ℝ =>
      s * suzukiStandardUpperAdjoint s * suzukiUpperSourceP s)
      atTop (nhds 2) := by
    have hmul := hp.mul hP
    simpa only [one_mul] using hmul
  change Tendsto (fun s : ℝ =>
    s * suzukiStandardUpperAdjoint s * suzukiUpperSourceP s +
      ∫ t in (s - 1)..s,
        suzukiStandardUpperAdjoint (t + 1) * suzukiUpperSourceP t)
    atTop (nhds 2)
  simpa only [add_zero] using hfirst.add hwindow
/-- No invocation of Proposition 11.8(iii): conservation transports the
independently computed value at infinity back to every finite `s ≥ 2`. -/
private theorem suzukiUpperSourcePairing_eq_two
    (hDDE : SuzukiUpperSourcePIntegralDDE)
    (hpDDE : SuzukiStandardUpperAdjointDDE)
    (hPtail : SuzukiUpperSourcePTail)
    (hptail : SuzukiStandardUpperAdjointScaledTail)
    (hwindow : SuzukiUpperSourcePairingWindowTail)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  let B := suzukiUpperSourcePairing suzukiStandardUpperAdjoint
  have hlim : Tendsto B atTop (nhds 2) :=
    tendsto_suzukiUpperSourcePairing_two hPtail hptail hwindow
  have hevent : ∀ᶠ x : ℝ in atTop, B x = B 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact suzukiUpperSourcePairing_eq_of_productionDDE hDDE hpDDE
      (x := (2 : ℝ)) (y := x) (by norm_num) hx
  have hconst : Tendsto B atTop (nhds (B 2)) :=
    tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)
  have hbase : B 2 = 2 := tendsto_nhds_unique hconst hlim
  rw [suzukiUpperSourcePairing_eq_of_productionDDE hDDE hpDDE
    (x := (2 : ℝ)) (y := s) (by norm_num) hs]
  exact hbase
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
/-- The genuine source sum `Q=T⁺+T⁻` tends to zero. -/
private theorem tendsto_suzukiProposition118SourceQ_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceQ atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ :=
    suzukiProposition118SourceQ_eventually_le_mul_exp hH
  apply squeeze_zero' (hbound.mono fun _ hs => hs.1)
    (hbound.mono fun _ hs => hs.2)
  simpa [mul_assoc] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D
/-- Each parity source tail tends to zero separately. -/
private theorem tendsto_suzukiProposition118Source_parity_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceTPlus atTop (𝓝 0) ∧
      Tendsto suzukiProposition118SourceTMinus atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceTPlus s ∧
        0 ≤ suzukiProposition118SourceTMinus s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact ⟨tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith)),
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)⟩
  have hbound : ∀ᶠ s : ℝ in atTop,
      suzukiProposition118SourceTPlus s ≤ suzukiProposition118SourceQ s ∧
        suzukiProposition118SourceTMinus s ≤ suzukiProposition118SourceQ s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hnonneg] with s hs hsign
    rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr hs)]
    exact ⟨le_add_of_nonneg_right hsign.2, le_add_of_nonneg_left hsign.1⟩
  have hQ := tendsto_suzukiProposition118SourceQ_zero hH
  exact ⟨squeeze_zero' (hnonneg.mono fun _ hs => hs.1)
      (hbound.mono fun _ hs => hs.1) hQ,
    squeeze_zero' (hnonneg.mono fun _ hs => hs.2)
      (hbound.mono fun _ hs => hs.2) hQ⟩
/-- The actual upper source tends to its Proposition 11.8 terminal value `2`. -/
private theorem suzukiUpperSourceP_tail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePTail := by
  rcases tendsto_suzukiProposition118Source_parity_zero hH with ⟨hp, hm⟩
  unfold SuzukiUpperSourcePTail
  have htail : Tendsto (fun s : ℝ =>
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add hp |>.sub hm
  apply htail.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
  rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]
end MathlibNt.SieveTheory
end

open MathlibNt
open MathlibNt.SieveTheory
open Filter Topology Set MeasureTheory intervalIntegral
open scoped Interval
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourcePairing_eq_two_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  apply suzukiUpperSourcePairing_eq_two
    (suzukiUpperSourceP_integralDDE_of_sourceContract hH)
  · intro u hu
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith)
  · exact suzukiUpperSourceP_tail_of_sourceContract hH
  · exact suzukiStandardUpperAdjoint_scaledTail
  · exact suzukiUpperSourcePairingWindowTail_of_sourceContract hH
  · exact hs
