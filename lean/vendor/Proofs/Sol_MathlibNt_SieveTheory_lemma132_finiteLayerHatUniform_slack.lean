/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.lemma132_finiteLayerHatUniform_slack`, Prove2Me theorem e519cb77-2e26-5171-83a8-5bcec0ab0553
  https://prove2.me/theorems/e519cb77-2e26-5171-83a8-5bcec0ab0553
Submission 6168e1e9-7c01-4bfe-b546-10cde0bc2559 by bm,
  submitted 2026-12-23 07:37 UTC, accepted 2026-12-23 07:39 UTC.
Statement by bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_lemma132_finiteLayerHatUniform_slack`;
  50 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Batteries.Tactic.OpenPrivate
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132EndpointSlack
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132ExactParityTail
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132Finit_865b865fc5ab
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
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

open private finiteSourceRecursionIndices from Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132ExactParityTail

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MeasureTheory intervalIntegral
open scoped Interval
/-- Normalized form of (9.1). -/
private theorem suzukiLayer_one (κ β s : ℝ) :
    suzukiLayer κ β 1 s = (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl
/-- Unnormalized source right-hand side in (9.1). -/
private theorem suzukiLayerNumerator_one (κ β s : ℝ) :
    suzukiLayerNumerator κ β 1 s =
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl
/-- Source-correct unnormalized right-hand side in (9.2). -/
private theorem suzukiLayerNumerator_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayerNumerator κ β (n + 2) s =
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl
/-- The division-form bridge is total, including at `s = 0`. -/
private theorem suzukiLayer_eq_inv_rpow_mul_numerator (κ β : ℝ) (n : ℕ) (s : ℝ) :
    suzukiLayer κ β n s =
      (s ^ κ)⁻¹ * suzukiLayerNumerator κ β n s := by
  cases n with
  | zero => simp [suzukiLayer, suzukiLayerNumerator]
  | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl
@[simp] private theorem baseLower_eq_upper {β s : ℝ} (hs : β + 1 ≤ s) :
    baseLower β s = β + 1 := by simp [baseLower, hs]
@[simp] private theorem recursionLower_eq_upper {β s : ℝ} {n : ℕ}
    (hs : β + n ≤ s) : recursionLower β s n = β + n := by
  simp [recursionLower, hs]
/-- Proposition 9.2(i), at the level of the source RHS. -/
private theorem suzukiLayerNumerator_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayerNumerator κ β n s = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          have hs' : β + 1 ≤ s := by norm_num at hs ⊢; exact hs
          rw [suzukiLayerNumerator_one, baseLower_eq_upper hs']
          exact intervalIntegral.integral_same
      | succ n =>
          have hlower : recursionLower β s (n + 2) = β + ((n : ℝ) + 2) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              (recursionLower_eq_upper (β := β) (s := s) (n := n + 2) hs)
          rw [suzukiLayerNumerator_succ_succ, hlower]
          exact intervalIntegral.integral_same
/-- Proposition 9.2(i), for a normalized finite layer. -/
private theorem suzukiLayer_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayer κ β n s = 0 := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayerNumerator_eq_zero_of_le κ β n hs, mul_zero]
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end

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
/-- Every source layer of index at least two is its normalized predecessor integral. -/
private theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [dPowDensity, Nat.cast_add, Nat.cast_ofNat] using
    suzukiLayerNumerator_succ_succ (1 : ℝ) β s k
/-- Support vanishing: after the largest source endpoint every summand, hence
its finite parity sum, is zero.  No parity-domain hypothesis is needed. -/
private theorem finiteSourceLayer_eq_zero_of_le (β : ℝ) (N : ℕ) {s : ℝ}
    (hs : β + N ≤ s) : finiteSourceLayer 1 β N s = 0 := by
  classical
  unfold finiteSourceLayer
  apply Finset.sum_eq_zero
  intro n hn
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hβnN : β + (n : ℝ) ≤ β + (N : ℝ) := by linarith
  have hns : β + n ≤ s := hβnN.trans hs
  rw [suzukiLayer_eq_zero_of_le 1 β n hns]
  split <;> rfl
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
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
set_option autoImplicit false
set_option maxHeartbeats 800000
private lemma finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    (∑ n ∈ finiteSourceRecursionIndices N,
      suzukiLayer 1 β (n - 1) (t - 1)) =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold finiteSourceRecursionIndices finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor <;> omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨n - 1, by omega, by omega⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1
private lemma shifted_predecessor_continuousOn
    {n : ℕ} (hn : 2 ≤ n) {x B : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    ContinuousOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Icc x B) := by
  have hc : ContinuousOn (suzukiLayer 1 2 (n - 1))
      (KappaOneModel.closedDomain 2 (n - 1)) := by
    apply (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) (n - 1)).continuous.congr
    intro s hs
    exact (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) s).symm
  apply hc.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  rcases ht with ⟨hxt, htB⟩
  unfold KappaOneModel.closedDomain KappaOneModel.eps
  simp only [Set.mem_Ici]
  have hmod : (n - 1) % 2 = 1 - n % 2 := by omega
  rw [hmod]
  have hnmod : n % 2 ≤ 1 := by omega
  have hsumNat : n % 2 + (1 - n % 2) = 1 := by omega
  have hsum : ((n % 2 : ℕ) : ℝ) + ((1 - n % 2 : ℕ) : ℝ) = 1 := by
    exact_mod_cast hsumNat
  change 2 - ((1 - n % 2 : ℕ) : ℝ) ≤ t - 1
  linarith
private lemma shifted_predecessor_zero
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 2 + (n : ℝ) ≤ t) :
    suzukiLayer 1 2 (n - 1) (t - 1) = 0 := by
  apply suzukiLayer_eq_zero_of_le
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hcast]
  linarith
private lemma suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn
/-- A continuous function vanishing beyond an endpoint has an integrable compact tail. -/
private lemma compact_tail_integral
    {f : ℝ → ℝ} {x B : ℝ}
    (hcont : ContinuousOn f (Icc x B))
    (hzero : ∀ t, B ≤ t → f t = 0) :
    IntegrableOn f (Ioi x) ∧
      (∫ t in Ioi x, f t) = ∫ t in min x B..B, f t := by
  by_cases hxb : x ≤ B
  · have hIcc : IntegrableOn f (Icc x B) := hcont.integrableOn_Icc
    have hIoc : IntegrableOn f (Ioc x B) :=
      hIcc.mono_set Ioc_subset_Icc_self
    have heq : (Ioi x).indicator f = (Ioc x B).indicator f := by
      funext t
      by_cases hxt : x < t
      · by_cases htB : t ≤ B
        · simp [Set.indicator, hxt, htB]
        · have hz : f t = 0 := hzero t (le_of_not_ge htB)
          simp [Set.indicator, hxt, htB, hz]
      · simp [Set.indicator, hxt]
    have hInd : Integrable ((Ioi x).indicator f) :=
      (hIoc.integrable_indicator measurableSet_Ioc).congr
        (Filter.Eventually.of_forall fun t => congrFun heq.symm t)
    refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hInd, ?_⟩
    rw [min_eq_left hxb, intervalIntegral.integral_of_le hxb,
      ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc, heq]
  · have hBx : B ≤ x := le_of_not_ge hxb
    have hzIoi : EqOn f 0 (Ioi x) := by
      intro t ht
      exact hzero t (hBx.trans ht.le)
    have hInt : IntegrableOn f (Ioi x) :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi x)).congr_fun
        (fun t ht => (hzIoi ht).symm) measurableSet_Ioi
    refine ⟨hInt, ?_⟩
    rw [min_eq_right hBx, intervalIntegral.integral_same]
    exact integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hzIoi ht)
private lemma suzukiLayer_finite_tail
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
      x * suzukiLayer 1 2 n x =
        ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
  let B : ℝ := 2 + (n : ℝ)
  have hcompact := compact_tail_integral
    (shifted_predecessor_continuousOn hn (B := B) hx)
    (fun t ht => shifted_predecessor_zero hn ht)
  refine ⟨hcompact.1, ?_⟩
  have hxpos : 0 < x := by
    have : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlower : recursionLower 2 x n = min x B := by
    unfold recursionLower B sourceEpsilon
    have hepsNat : n % 2 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2))
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hepsNat
    have hmax : max x (2 + (n % 2 : ℕ)) = x := by
      apply max_eq_left
      linarith
    rw [hmax]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
  rw [suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x hn, hlower]
  exact hcompact.2.symm
private lemma finiteSourceLayer_eq_recursion_sum
    {N : ℕ} {x : ℝ}
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    finiteSourceLayer 1 2 N x =
      ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 2 n x := by
  classical
  unfold finiteSourceLayer finiteSourceRecursionIndices
  symm
  conv_rhs => rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  · intro n hn hnsmall
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : n = 1 := by
      have : ¬ 2 ≤ n := by
        intro h2
        apply hnsmall
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h2, hn.1.2⟩, hn.2⟩
      omega
    subst n
    apply suzukiLayer_eq_zero_of_le
    have hNodd : N % 2 = 1 := by omega
    rw [hNodd] at hx
    norm_num at hx
    norm_num
    linarith
/-- The finite-tail identity at the exact lower threshold used by the recursive
numerator: `2` on even layers and `3` on odd layers.

The weaker hypothesis `x ∈ parityDomain 2 N` is sufficient on the even branch,
but not on the odd branch: there it only says `1 < x`, while the recursive
lower endpoint remains clamped at `3`. -/
private theorem Lemma132FiniteTailIdentity_exactRecursionThreshold :
    ∀ (N : ℕ) (x : ℝ), 2 ≤ N →
      2 + ((N % 2 : ℕ) : ℝ) ≤ x →
      IntegrableOn (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) ∧
      x * finiteSourceLayer 1 2 N x =
        ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
  intro N x _hN hx
  let S := finiteSourceRecursionIndices N
  have hterm : ∀ n ∈ S,
      IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
        x * suzukiLayer 1 2 n x =
          ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hmem.1).1
    have hnpar : n % 2 = N % 2 := hmem.2
    apply suzukiLayer_finite_tail hn2
    rw [hnpar]
    exact hx
  have hsumInt : IntegrableOn
      (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) :=
    integrable_finsetSum S (fun n hn => (hterm n hn).1)
  have hfun : (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) =
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) := by
    funext t
    exact finiteSourceRecursionIntegrand_eq 2 N t
  have htargetInt : IntegrableOn
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) := by
    rwa [← hfun]
  refine ⟨htargetInt, ?_⟩
  rw [finiteSourceLayer_eq_recursion_sum hx, Finset.mul_sum]
  calc
    (∑ n ∈ S, x * suzukiLayer 1 2 n x) =
        ∑ n ∈ S, ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hterm n hn).2
    _ = ∫ t in Ioi x, ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1) := by
          symm
          exact integral_finsetSum S (fun n hn => (hterm n hn).1)
    _ = ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
          apply integral_congr_ae
          filter_upwards [] with t
          exact finiteSourceRecursionIntegrand_eq 2 N t
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
set_option autoImplicit false
private lemma suzukiLayerNumerator_eq_sourceRecursion_of_two_le_local_copy
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn
private lemma weighted_suzukiLayer_odd_lowStrip
    {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 n x = 3 * suzukiLayer 1 2 n 3 := by
  have hlowerx : recursionLower 2 x n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    rw [max_eq_right hx3]
    apply min_eq_left
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlower3 : recursionLower 2 3 n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum : suzukiLayerNumerator 1 2 n x =
      suzukiLayerNumerator 1 2 n 3 := by
    rw [suzukiLayerNumerator_eq_sourceRecursion_of_two_le_local_copy 2 x (by omega),
      suzukiLayerNumerator_eq_sourceRecursion_of_two_le_local_copy 2 3 (by omega),
      hlowerx, hlower3]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    show (3 : ℝ) ^ (1 : ℝ) = 3 by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
    ← mul_assoc]
  norm_num [hnum]
private lemma weighted_suzukiLayer_one_lowStrip
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 1 x = 3 - x := by
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp
/-- For every odd finite depth at least three, the part of the weighted source
layer visible below the recursive clamp `3` consists exactly of the first-layer
segment `3 - x`; every higher odd summand has the same weighted numerator as at
`x = 3`. -/
private theorem finiteSourceLayer_odd_lowStrip_exact
    (N : ℕ) (x : ℝ) (hN : 3 ≤ N) (hodd : N % 2 = 1)
    (hx1 : 1 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 N x =
      (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := by
  classical
  have hx0 : 0 < x := by linarith
  have hbase := weighted_suzukiLayer_one_lowStrip hx0 hx3
  let S : Finset ℕ := Finset.Icc 1 N
  have hmem : 1 ∈ S := by
    simp [S]
    omega
  have hpoint : ∀ n ∈ S,
      x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
        (if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      have hz : suzukiLayer 1 2 1 3 = 0 := by
        apply suzukiLayer_eq_zero_of_le
        norm_num
      simp only [Nat.one_mod, hodd, if_true, hz, mul_zero, add_zero]
      exact hbase
    · by_cases hnpar : n % 2 = N % 2
      · have hnodd : n % 2 = 1 := by omega
        have hnIcc : n ∈ Finset.Icc 1 N := hn
        have hn3 : 3 ≤ n := by
          have hn_ge_one : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          omega
        simp only [hn1, if_false, zero_add, hnpar, if_true]
        exact weighted_suzukiLayer_odd_lowStrip hn3 hnodd hx0 hx3
      · simp [hn1, hnpar]
  have hfirst : (∑ n ∈ S, if n = 1 then (3 - x) else 0) = 3 - x := by
    simp [hmem]
  unfold finiteSourceLayer
  change x * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
    (3 - x) + 3 * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)
  rw [Finset.mul_sum]
  calc
    (∑ n ∈ S,
        x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0)) =
        ∑ n ∈ S, ((if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)) := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = (∑ n ∈ S, if n = 1 then 3 - x else 0) +
        ∑ n ∈ S, 3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (3 - x) + 3 * (∑ n ∈ S,
        if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [hfirst, Finset.mul_sum]
end MathlibNt.SieveTheory
end

section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- The delayed DDE integrand is integrable on every tail beyond the threshold. -/
private theorem integrableOn_hatTailIntegrand_Ioi
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    IntegrableOn (hatTailIntegrand H sign) (Ioi a) := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have hi : IntegrableOn f' (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero sign)
  have hineg := hi.neg
  change IntegrableOn (fun t => -f' t) (Ioi a) at hineg
  dsimp only [f'] at hineg
  simpa only [neg_neg] using hineg
/-- κ=1 tail identity obtained by integrating the Section 13 DDE to infinity. -/
private theorem integral_Ioi_hatTailIntegrand
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    (∫ t in Ioi a, hatTailIntegrand H sign t) = weightedHat H sign a := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero sign)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
private lemma finiteSourceLayer_one_eq_suzukiLayer_one (x : ℝ) :
    finiteSourceLayer 1 2 1 x = suzukiLayer 1 2 1 x := by
  simp [finiteSourceLayer]
private lemma weighted_finiteSourceLayer_one_of_le_three
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 1 x = 3 - x := by
  rw [finiteSourceLayer_one_eq_suzukiLayer_one]
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp
/-- Pointwise fixed-witness form of the direct base case. -/
private theorem lemma132_base_one_direct_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 1 →
      x * finiteSourceLayer 1 2 1 x ≤
        2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by
  intro x hxdom
  have hx1 : 1 < x := by
    norm_num [KappaOneModel.parityDomain] at hxdom ⊢
    exact hxdom
  have hx0 : 0 < x := by linarith
  by_cases hx3 : x ≤ 3
  · have hfinite := weighted_finiteSourceLayer_one_of_le_three hx0 hx3
    have hhat : x ^ 2 * H.T (ErrorSign.ofDepth 1) x = 1 := by
      have hi := hH.initial_plus x hx0 (by norm_num; exact hx3)
      norm_num [weightedHat] at hi ⊢
      exact hi
    rw [hfinite]
    calc
      3 - x ≤ 2 * 1 := by linarith
      _ = 2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
        congrArg (fun z : ℝ => 2 * z) hhat.symm
      _ = 2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
  · have h3x : 3 ≤ x := le_of_not_ge hx3
    have hzero : finiteSourceLayer 1 2 1 x = 0 :=
      finiteSourceLayer_eq_zero_of_le 2 1 (by norm_num; exact h3x)
    rw [hzero, mul_zero]
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth 1) x :=
      (hH.positive _ x hx0).le
    positivity
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 800000
/-- The Section 13 plus-tail identity remains valid at the closed threshold
`a = 3`.  The published open-tail lemma cannot be applied directly there, so
we apply the same improper-FTC theorem using continuity at `3` and the DDE on
`(3,∞)`. -/
private theorem integral_Ioi_hatTailIntegrand_plus_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), hatTailIntegrand H .plus t) =
        weightedHat H .plus 3 := by
  let f : ℝ → ℝ := weightedHat H .plus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .plus t
  have hTcont : ContinuousAt (H.T .plus) 3 :=
    (hH.continuous .plus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (3 : ℝ)) 3 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (3 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .plus x (by
        have hx' : 3 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (3 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 3 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .minus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (3 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  have htail : IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (3 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
/-- The unweighted delayed minus tail defining `lemma132HatTailSlack` is finite. -/
private theorem integrableOn_lemma132HatTailSlack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => H.T .minus (t - 1)) (Ioi (3 : ℝ)) := by
  have htail := (integral_Ioi_hatTailIntegrand_plus_three hH).1
  apply htail.mono'
  · apply ContinuousOn.aestronglyMeasurable
    · apply (hH.continuous .minus).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      have ht' : 3 < t := ht
      change 0 < t - 1
      linarith [ht']
    · exact measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    have hpos : 0 < H.T .minus (t - 1) :=
      hH.positive .minus (t - 1) (by linarith [ht'])
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    dsimp only [hatTailIntegrand, ErrorSign.opposite]
    nlinarith [ht']
/-- The endpoint slack is strictly positive. -/
private theorem lemma132HatTailSlack_pos
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    0 < lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  have hu := integrableOn_lemma132HatTailSlack hH
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (3 : ℝ))] u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    exact (hH.positive .minus (t - 1) (by linarith [ht'])).le
  rw [lemma132HatTailSlack]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hu).2
  have hsubset : Ioc (3 : ℝ) 4 ⊆ Function.support u := by
    intro t ht
    exact ne_of_gt (hH.positive .minus (t - 1) (by linarith [ht.1]))
  calc
    0 < (volume.restrict (Ioi (3 : ℝ))) (Ioc 3 4) := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      simp only [Ioc_inter_Ioi, max_eq_left (by norm_num : (3 : ℝ) ≤ 3)]
      rw [Real.volume_Ioc]
      norm_num
    _ ≤ (volume.restrict (Ioi (3 : ℝ))) (Function.support u) :=
      measure_mono hsubset
/-- Closed-threshold decomposition: the shifted weighted tail is exactly the
normalized plus hat value minus the strictly positive slack. -/
private theorem lemma132_weightedHat_plus_three_endpoint_slack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => (t - 1) * H.T .minus (t - 1)) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) =
        weightedHat H .plus 3 - lemma132HatTailSlack H ∧
      weightedHat H .plus 3 - lemma132HatTailSlack H =
        1 - lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  let v : ℝ → ℝ := fun t => (t - 1) * H.T .minus (t - 1)
  have htail := integral_Ioi_hatTailIntegrand_plus_three hH
  have hu : IntegrableOn u (Ioi (3 : ℝ)) := integrableOn_lemma132HatTailSlack hH
  have hv : IntegrableOn v (Ioi (3 : ℝ)) := by
    have hd := htail.1.sub hu
    exact hd.congr (ae_of_all _ fun t => by
      dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
      ring)
  refine ⟨hv, ?_, ?_⟩
  · have hadd := MeasureTheory.integral_add hv hu
    have hpoint : (fun t => v t + u t) = hatTailIntegrand H .plus := by
      funext t
      dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
      ring
    rw [hpoint] at hadd
    rw [lemma132HatTailSlack]
    dsimp only [v, u] at hadd ⊢
    linarith [htail.2]
  · have hinit := hH.initial_plus 3 (by norm_num) (by norm_num)
    have hval : weightedHat H .plus 3 = 1 := by
      norm_num at hinit ⊢
      exact hinit
    rw [hval]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 800000
private lemma pred_parityDomain_of_exact_threshold
    (N : ℕ) {x t : ℝ}
    (hN : 2 ≤ N) (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) (ht : t ∈ Ioi x) :
    t - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) := by
  change x < t at ht
  have hflip : (N - 1) % 2 = 1 - N % 2 := by omega
  have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith
/-- The ordinary hat-tail identity at the closed even threshold. -/
private lemma integral_Ioi_hatTailIntegrand_minus_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) ∧
      (∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t) =
        weightedHat H .minus 2 := by
  let f : ℝ → ℝ := weightedHat H .minus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .minus t
  have hTcont : ContinuousAt (H.T .minus) 2 :=
    (hH.continuous .minus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (2 : ℝ)) 2 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .minus x (by
        have hx' : 2 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (2 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 2 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .plus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (2 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  have htail : IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (2 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
/-- Keeping the factor `t - 1` after cancellation only improves the ordinary
hat-tail bound.  At closed thresholds the endpoint identities are used. -/
private lemma shiftedHatTail_le_weightedHat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (N : ℕ) (x : ℝ) (_hN : 2 ≤ N)
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn
        (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
        (Ioi x) ∧
      (∫ t in Ioi x,
          (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
        weightedHat H (ErrorSign.ofDepth N) x := by
  have hx2 : 2 ≤ x := by
    have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hshift_meas : AEStronglyMeasurable
      (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
      (volume.restrict (Ioi x)) := by
    apply ContinuousOn.aestronglyMeasurable
    · apply (continuousOn_id.sub continuousOn_const).mul
      apply (hH.continuous (ErrorSign.ofDepth N).opposite).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      change x < t at ht
      change 0 < t - 1
      linarith
    · exact measurableSet_Ioi
  have norm_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      ‖(t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)‖ ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hT0)]
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  have point_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1) ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hEven
    by_cases hxeq : x = 2
    · subst x
      rw [hsign]
      rcases integral_Ioi_hatTailIntegrand_minus_two hH with ⟨hHatInt, hHatEq⟩
      have hShiftInt : IntegrableOn
          (fun t => (t - 1) * H.T .plus (t - 1)) (Ioi (2 : ℝ)) := by
        apply hHatInt.mono'
        · simpa [hsign, ErrorSign.opposite] using hshift_meas
        · simpa [hsign, ErrorSign.opposite] using norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi (2 : ℝ), (t - 1) * H.T .plus (t - 1)) ≤
            ∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have hT0 : 0 ≤ H.T .plus (t - 1) :=
              (hH.positive _ _ (by linarith [show (2 : ℝ) < t from ht])).le
            dsimp only [hatTailIntegrand, ErrorSign.opposite]
            exact mul_le_mul_of_nonneg_right
              (by linarith [show (2 : ℝ) < t from ht]) hT0)
        _ = weightedHat H .minus 2 := hHatEq
    · have hxgt : 2 < x := lt_of_le_of_ne hx2 (Ne.symm hxeq)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
  · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
    have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hOdd
    rw [hmod] at hx
    norm_num at hx
    by_cases hx3 : x = 3
    · subst x
      rw [hsign]
      rcases lemma132_weightedHat_plus_three_endpoint_slack hH with ⟨hInt, hEq, _⟩
      refine ⟨by simpa only [ErrorSign.opposite] using hInt, ?_⟩
      change (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) ≤
        weightedHat H .plus 3
      rw [hEq]
      exact sub_le_self _ (lemma132HatTailSlack_pos hH).le
    · have hxgt : 3 < x := lt_of_le_of_ne hx (Ne.symm hx3)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_lemma132_finiteLayerHatUniform_slack
    {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) :
    Section13FiniteLayerHatUniform H := by
  let δ : ℝ := lemma132HatTailSlack H
  let C : ℝ := max 2 (2 / δ)
  have hδ : 0 < δ := lemma132HatTailSlack_pos hH
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 2 ≤ C * δ := by
    calc
      2 = (2 / δ) * δ := by field_simp
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  refine ⟨C, hC1, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro x hN hxdom
      by_cases hN1 : N = 1
      · subst N
        have hbase := lemma132_base_one_direct_two hH x hxdom
        have hx1 : 1 < x := by
          change 2 - 1 < x at hxdom
          norm_num at hxdom
          exact hxdom
        have hweight0 : 0 ≤ x ^ 2 * H.T (ErrorSign.ofDepth 1) x :=
          mul_nonneg (sq_nonneg x) (hH.positive _ x (by linarith)).le
        calc
          x * finiteSourceLayer 1 2 1 x ≤
              2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) := by
                simpa only [mul_assoc] using hbase
          _ ≤ C * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
            mul_le_mul_of_nonneg_right hC2 hweight0
          _ = C * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
      · have hN2 : 2 ≤ N := by omega
        have hpred : 1 ≤ N - 1 := by omega
        have hsignPred : ErrorSign.ofDepth (N - 1) =
            (ErrorSign.ofDepth N).opposite :=
          ErrorSign.ofDepth_pred_eq_opposite (by omega)
        have predecessor_bound (y : ℝ)
            (hy : 2 + ((N % 2 : ℕ) : ℝ) ≤ y) :
            ∀ t ∈ Ioi y,
              finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
          intro t ht
          have htdom := pred_parityDomain_of_exact_threshold N hN2 hy ht
          have hIH := ih (N - 1) (by omega) (t - 1) hpred htdom
          rw [hsignPred] at hIH
          have ht1 : 0 < t - 1 := by
            have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            change y < t at ht
            linarith
          apply le_of_mul_le_mul_left _ ht1
          calc
            (t - 1) * finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * (t - 1) ^ 2 *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1) := hIH
            _ = (t - 1) *
                (C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1))) := by ring
        have high_bound : ∀ y : ℝ,
            2 + ((N % 2 : ℕ) : ℝ) ≤ y →
            y * finiteSourceLayer 1 2 N y ≤
              C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
          intro y hy
          rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N y hN2 hy with
            ⟨hFinInt, hFinTail⟩
          rcases shiftedHatTail_le_weightedHat hH N y hN2 hy with
            ⟨hShiftInt, hShiftTail⟩
          have hpoint := predecessor_bound y hy
          have hIntegral :
              (∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                ∫ t in Ioi y,
                  C * ((t - 1) *
                    H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
            apply MeasureTheory.integral_mono_ae hFinInt (hShiftInt.const_mul C)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hpoint t ht
          rw [MeasureTheory.integral_const_mul] at hIntegral
          calc
            y * finiteSourceLayer 1 2 N y =
                ∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1) := hFinTail
            _ ≤ C * (∫ t in Ioi y,
                  (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) := hIntegral
            _ ≤ C * weightedHat H (ErrorSign.ofDepth N) y := by
              exact mul_le_mul_of_nonneg_left hShiftTail hC0
            _ = C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
              rw [weightedHat]
              ring
        rcases Nat.even_or_odd N with hEven | hOdd
        · have hmod : N % 2 = 0 := Nat.even_iff.mp hEven
          apply high_bound x
          unfold KappaOneModel.parityDomain at hxdom
          rw [hmod] at hxdom ⊢
          norm_num at hxdom ⊢
          exact hxdom
        · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
          by_cases hx3 : x ≤ 3
          · have hx1 : 1 < x := by
              unfold KappaOneModel.parityDomain at hxdom
              rw [hmod] at hxdom
              norm_num at hxdom
              exact hxdom
            have hsource := finiteSourceLayer_odd_lowStrip_exact
              N x (by omega) hmod hx1 hx3
            rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N 3 hN2
                (by rw [hmod]; norm_num) with ⟨hFinInt3, hFinTail3⟩
            rcases lemma132_weightedHat_plus_three_endpoint_slack hH with
              ⟨hShiftInt3, hShiftEq3, hWeightEq3⟩
            have hpoint3 := predecessor_bound 3 (by rw [hmod]; norm_num)
            have hIntegral3 :
                (∫ t in Ioi (3 : ℝ), finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                  ∫ t in Ioi (3 : ℝ),
                    C * ((t - 1) * H.T .minus (t - 1)) := by
              apply MeasureTheory.integral_mono_ae hFinInt3
                (hShiftInt3.const_mul C)
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              simpa [ErrorSign.ofDepth_of_odd hOdd, ErrorSign.opposite] using hpoint3 t ht
            rw [MeasureTheory.integral_const_mul, hShiftEq3, hWeightEq3] at hIntegral3
            have hAtThreeSlack :
                3 * finiteSourceLayer 1 2 N 3 ≤ C * (1 - δ) := by
              rw [hFinTail3]
              simpa [δ] using hIntegral3
            have hsign : ErrorSign.ofDepth N = .plus :=
              ErrorSign.ofDepth_of_odd hOdd
            have hhatx := hH.initial_plus x (by linarith) (by norm_num; exact hx3)
            have hweightedx : x ^ 2 * H.T .plus x = 1 := by
              norm_num [weightedHat] at hhatx ⊢
              exact hhatx
            calc
              x * finiteSourceLayer 1 2 N x =
                  (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := hsource
              _ ≤ (3 - x) + C * (1 - δ) := add_le_add (le_refl _) hAtThreeSlack
              _ ≤ 2 + C * (1 - δ) := by linarith
              _ ≤ C := by nlinarith
              _ = C * (x ^ 2 * H.T .plus x) := by rw [hweightedx, mul_one]
              _ = C * x ^ 2 * H.T (ErrorSign.ofDepth N) x := by rw [hsign]; ring
          · apply high_bound x
            rw [hmod]
            norm_num
            exact le_of_not_ge hx3
