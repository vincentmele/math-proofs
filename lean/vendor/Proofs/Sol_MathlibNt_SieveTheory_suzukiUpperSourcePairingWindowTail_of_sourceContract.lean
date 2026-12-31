/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.suzukiUpperSourcePairingWindowTail_of_sourceContract`, Prove2Me theorem 5c282d97-bf87-57cb-b4be-545bf4b27668
  https://prove2.me/theorems/5c282d97-bf87-57cb-b4be-545bf4b27668
Submission b67c6f7e-8e5b-4ace-94bc-5332efed1098 by bm,
  submitted 2026-12-23 07:39 UTC, accepted 2026-12-23 07:40 UTC.
Statement by bm, published 2026-12-23 07:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract`;
  46 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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
/-- The moving-window term in the upper-source pairing tends to zero once the
source tends to `2`; the standard-adjoint scaled tail is supplied by its actual
Laplace-integral producer. -/
private theorem suzukiUpperSourcePairingWindowTail_of_sourceTail
    (hP : SuzukiUpperSourcePTail) :
    SuzukiUpperSourcePairingWindowTail := by
  unfold SuzukiUpperSourcePTail at hP
  have hp : SuzukiStandardUpperAdjointScaledTail :=
    suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  unfold SuzukiUpperSourcePairingWindowTail
  rw [Metric.tendsto_atTop] at hP hp ⊢
  intro ε hε
  obtain ⟨NP, hNP⟩ := hP 1 zero_lt_one
  obtain ⟨Np, hNp⟩ := hp 1 zero_lt_one
  refine ⟨max (max (NP + 1) Np) (max 2 (7 / ε)), ?_⟩
  intro s hs
  have hsNP : NP + 1 ≤ s :=
    le_trans (le_max_left (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hsNp : Np ≤ s :=
    le_trans (le_max_right (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hs2 : 2 ≤ s :=
    le_trans (le_max_left 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    have heps : 6 / s ≤ 6 / (7 / ε) := by
      gcongr
      exact le_trans (le_max_right 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
    have hcalc : 6 / (7 / ε) < ε := by
      field_simp
      nlinarith
    exact heps.trans_lt hcalc
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htNP : NP ≤ t := by linarith [hsNP, ht.1]
    have htNp : Np ≤ t + 1 := hsNp.trans htS
    have hPb := hNP t htNP
    have hpb := hNp (t + 1) htNp
    rw [Real.dist_eq] at hPb hpb
    have hPnorm : ‖suzukiUpperSourceP t‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      have : |suzukiUpperSourceP t| < 3 := by
        rw [abs_sub_lt_iff] at hPb
        rw [abs_lt]
        constructor <;> linarith [hPb.1, hPb.2]
      exact this.le
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      have : |(t + 1) * suzukiStandardUpperAdjoint (t + 1)| < 2 := by
        rw [abs_sub_lt_iff] at hpb
        rw [abs_lt]
        constructor <;> linarith [hpb.1, hpb.2]
      exact this.le
    have htpos : 0 < t + 1 := hspos.trans_le htS
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by
          field_simp]
    rw [norm_mul, norm_div]
    simp only [Real.norm_eq_abs, abs_of_pos htpos]
    calc
      ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ /
            (t + 1) * ‖suzukiUpperSourceP t‖
          ≤ 2 / (t + 1) * 3 := by gcongr
      _ ≤ 2 / s * 3 := by gcongr
      _ = 6 / s := by ring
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

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiUpperSourcePairingWindowTail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePairingWindowTail :=
  suzukiUpperSourcePairingWindowTail_of_sourceTail
    (suzukiUpperSourceP_tail_of_sourceContract hH)
