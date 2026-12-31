/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.suzukiProposition118SourceTPlus_weighted_sub`, Prove2Me theorem b0293030-a6e8-5f8f-aa93-fe70e540ea58
  https://prove2.me/theorems/b0293030-a6e8-5f8f-aa93-fe70e540ea58
Submission 73027dde-593b-4a11-912b-bb7f29d23c1a by bm,
  submitted 2026-12-23 07:39 UTC, accepted 2026-12-23 07:40 UTC.
Statement by bm, published 2026-12-23 07:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiProposition118SourceTPlus_weighted_sub`;
  38 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132Finit_865b865fc5ab
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87Finite_5132f965aef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLowerSieveFac_c50bafb2a0ab
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_f93f98db51d0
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
import Theorems.Thm_MathlibNt_SieveTheory_lemma132_finiteLayerHatUniform_slack

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MeasureTheory intervalIntegral
open scoped Interval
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
/-- Cancellation is valid whenever the normalizing factor is nonzero. -/
private theorem rpow_mul_suzukiLayer_of_ne (κ β : ℝ) (n : ℕ) (s : ℝ)
    (hs : s ^ κ ≠ 0) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator]
  field_simp
/-- The source equation `s^κ fₙ(s) = RHSₙ(s)` after legal cancellation on the
positive Suzuki domain. -/
private theorem rpow_mul_suzukiLayer (κ β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  exact rpow_mul_suzukiLayer_of_ne κ β n s
    (ne_of_gt (Real.rpow_pos_of_pos hs κ))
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
/-- Every source layer of index at least two is its normalized predecessor integral. -/
private theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [dPowDensity, Nat.cast_add, Nat.cast_ofNat] using
    suzukiLayerNumerator_succ_succ (1 : ℝ) β s k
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
end ErrorSign
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
/-- Each term selected in the aggregate recursion integrand is literally the
normalized predecessor occurring on the right side of source equation `(9.2)`. -/
private theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn
end MathlibNt.SieveTheory.SwitchingPrinciple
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
private theorem suzukiLayer_weighted_eq_integral_to_upper
    {β s : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hs : β + sourceEpsilon n ≤ s) :
    s * suzukiLayer 1 β n s =
      ∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1) := by
  have hs0 : 0 < s := by
    have heps : (0 : ℝ) ≤ sourceEpsilon n := Nat.cast_nonneg _
    linarith
  rw [show s * suzukiLayer 1 β n s = suzukiLayerNumerator 1 β n s by
    simpa using rpow_mul_suzukiLayer 1 β n hs0]
  rw [SwitchingPrinciple.suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s hn]
  have hlower : recursionLower β s n = min s (β + n) := by
    unfold recursionLower
    rw [max_eq_left (by simpa [sourceEpsilon] using hs)]
  rw [hlower]
  by_cases hsb : s ≤ β + n
  · rw [min_eq_left hsb]
  · have hbs : β + n ≤ s := le_of_not_ge hsb
    rw [min_eq_right hbs, intervalIntegral.integral_same]
    symm
    calc
      (∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1)) =
          ∫ _t in s..(β + n), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hbs] at ht
        apply suzukiLayer_eq_zero_of_le
        have hnsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
        linarith [ht.1, hnsub]
      _ = 0 := intervalIntegral.integral_zero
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
set_option maxHeartbeats 800000
/-- Above its parity threshold, a recursive source layer has the unclipped
integral representation.  The integrand vanishes beyond the nominal upper
endpoint, so this remains true when `s` itself is beyond that endpoint. -/
private theorem weighted_suzukiLayer_eq_integral_to_upper
    {β s : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hs : β + sourceEpsilon n ≤ s) :
    s * suzukiLayer 1 β n s =
      ∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1) := by
  exact suzukiLayer_weighted_eq_integral_to_upper hβ hn hs
/-- Termwise finite-layer integral recurrence on a common parity threshold. -/
private theorem weighted_suzukiLayer_sub
    {β x y : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hx : β + sourceEpsilon n ≤ x) (hxy : x ≤ y) :
    y * suzukiLayer 1 β n y - x * suzukiLayer 1 β n x =
      -(∫ t in x..y, suzukiLayer 1 β (n - 1) (t - 1)) := by
  have hy : β + sourceEpsilon n ≤ y := hx.trans hxy
  rw [weighted_suzukiLayer_eq_integral_to_upper hβ hn hy,
    weighted_suzukiLayer_eq_integral_to_upper hβ hn hx]
  have intervalIntegrable_of_threshold : ∀ {a b : ℝ},
      β + sourceEpsilon n ≤ a → β + sourceEpsilon n ≤ b →
      IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
        volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer β (n - 1) (t - 1)) (Set.uIcc a b) := by
      apply (KappaOneModel.regular hβ (n - 1)).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      have hpar : n % 2 + (n - 1) % 2 = 1 := by omega
      have hparR : ((n % 2 : ℕ) : ℝ) + ((n - 1) % 2 : ℕ) = 1 := by
        exact_mod_cast hpar
      have ha' : β + (n % 2 : ℕ) ≤ a := by simpa [sourceEpsilon] using ha
      have hb' : β + (n % 2 : ℕ) ≤ b := by simpa [sourceEpsilon] using hb
      have htLower : β + (n % 2 : ℕ) ≤ t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht
        · exact ha'.trans ht.1
        · exact hb'.trans ht.1
      dsimp
      linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer β (n - 1) (t - 1)).symm
  have hb : β + sourceEpsilon n ≤ β + n := by
    have heps : sourceEpsilon n ≤ n := by unfold sourceEpsilon; omega
    have hepsR : (sourceEpsilon n : ℝ) ≤ (n : ℝ) := by exact_mod_cast heps
    linarith
  have hxi := intervalIntegrable_of_threshold hx hb
  have hyi := intervalIntegrable_of_threshold hy hb
  have hxyi := intervalIntegrable_of_threshold hx hy
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxyi hyi
  linarith
/-- Nonnegative Tonelli/`tsum` exchange on an oriented compact interval.  The
summability hypothesis is on the (nonnegative) layer integrals themselves. -/
private theorem intervalIntegral_tsum_of_nonneg
    {f : ℕ → ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hint : ∀ k, IntervalIntegrable (f k) volume x y)
    (hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t)
    (hsum : Summable (fun k => ∫ t in x..y, f k t)) :
    (∫ t in x..y, ∑' k, f k t) = ∑' k, ∫ t in x..y, f k t := by
  let g : ℕ → ℝ → ℝ := fun k => (Set.Ioc x y).indicator (f k)
  have hgint : ∀ k, Integrable (g k) volume := by
    intro k
    simpa [g] using (hint k).1.integrable_indicator measurableSet_Ioc
  have hgmeas : ∀ k, AEStronglyMeasurable (g k) volume :=
    fun k => (hgint k).aestronglyMeasurable
  have hg0 : ∀ k, 0 ≤ᵐ[volume] g k := by
    intro k
    filter_upwards [] with t
    by_cases ht : t ∈ Set.Ioc x y
    · simp [g, ht, hnonneg k t ⟨ht.1.le, ht.2⟩]
    · simp [g, ht]
  have hint0 : ∀ k, 0 ≤ ∫ t in x..y, f k t := by
    intro k
    exact intervalIntegral.integral_nonneg hxy (hnonneg k)
  have hlin : ∀ k, (∫⁻ t, ‖g k t‖ₑ ∂volume) =
      ENNReal.ofReal (∫ t in x..y, f k t) := by
    intro k
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hgint k) (hg0 k)
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hxy] at hof
    calc
      (∫⁻ t, ‖g k t‖ₑ ∂volume) = ∫⁻ t, ENNReal.ofReal (g k t) ∂volume := by
        apply lintegral_congr
        intro t
        have ht0 : 0 ≤ g k t := by
          by_cases ht : t ∈ Set.Ioc x y
          · simp [g, ht, hnonneg k t ⟨ht.1.le, ht.2⟩]
          · simp [g, ht]
        simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg ht0]
      _ = ENNReal.ofReal (∫ t in x..y, f k t) := hof.symm
  have hlinTop : ∑' k, ∫⁻ t, ‖g k t‖ₑ ∂volume ≠ ∞ := by
    rw [show (∑' k, ∫⁻ t, ‖g k t‖ₑ ∂volume) =
        ∑' k, ENNReal.ofReal (∫ t in x..y, f k t) by
      congr 1
      funext k
      exact hlin k]
    rw [← ENNReal.ofReal_tsum_of_nonneg hint0 hsum]
    exact ENNReal.ofReal_ne_top
  have htonelli := MeasureTheory.integral_tsum hgmeas hlinTop
  rw [intervalIntegral.integral_of_le hxy]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  calc
    (∫ t, (Set.Ioc x y).indicator (fun t => ∑' k, f k t) t ∂volume) =
        ∫ t, ∑' k, g k t ∂volume := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      by_cases ht : t ∈ Set.Ioc x y
      · simp [g, ht]
      · simp [g, ht]
    _ = ∑' k, ∫ t, g k t ∂volume := htonelli
    _ = ∑' k, ∫ t in x..y, f k t := by
      congr 1
      funext k
      rw [show g k = (Set.Ioc x y).indicator (f k) by rfl,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hxy]
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval ENNReal
open Finset Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt
open MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiProposition118SourceTPlus_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceTPlus y -
        x * suzukiProposition118SourceTPlus x =
      -(∫ t in x..y, suzukiProposition118SourceTMinus (t - 1)) := by
  have hy : 3 ≤ y := hx.trans hxy
  have hxsum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH
    (by linarith : 1 < x)
  have hysum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH
    (by linarith : 1 < y)
  have htailx : Summable (fun k => suzukiLayer 1 2 (2 * (k + 1) + 1) x) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hxsum.comp_injective (i := fun k : ℕ => k + 1)
        (by intro a b hab; exact Nat.add_right_cancel hab)
  have htaily : Summable (fun k => suzukiLayer 1 2 (2 * (k + 1) + 1) y) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hysum.comp_injective (i := fun k : ℕ => k + 1)
        (by intro a b hab; exact Nat.add_right_cancel hab)
  let f : ℕ → ℝ → ℝ := fun k t => suzukiLayer 1 2 (2 * (k + 1)) (t - 1)
  have hterm : ∀ k,
      y * suzukiLayer 1 2 (2 * k + 3) y -
          x * suzukiLayer 1 2 (2 * k + 3) x =
        -(∫ t in x..y, f k t) := by
    intro k
    have h :=
      weighted_suzukiLayer_sub (β := (2 : ℝ)) (n := 2 * k + 3)
        (by norm_num) (by omega) (by
          have heps : sourceEpsilon (2 * k + 3) = 1 := by
            unfold sourceEpsilon
            omega
          rw [heps]
          norm_num
          exact hx) hxy
    change y * suzukiLayer 1 2 (2 * k + 3) y -
        x * suzukiLayer 1 2 (2 * k + 3) x =
      -(∫ t in x..y, suzukiLayer 1 2 (2 * (k + 1)) (t - 1))
    have hk : 2 * k + 3 - 1 = 2 * (k + 1) := by omega
    simpa only [hk] using h
  have hint : ∀ k, IntervalIntegrable (f k) volume x y := by
    intro k
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer 2 (2 * (k + 1)) (t - 1)) (Set.uIcc x y) := by
      apply (KappaOneModel.regular (by norm_num) (2 * (k + 1))).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> norm_num at * <;> linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 (2 * (k + 1)) (t - 1)).symm
  have hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t := by
    intro k t ht
    rw [show f k t = KappaOneModel.layer 2 (2 * (k + 1)) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer 2 (2 * (k + 1)) (t - 1)).symm]
    apply (KappaOneModel.regular (by norm_num) (2 * (k + 1))).nonneg
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    norm_num
    linarith [ht.1]
  have hsumInt : Summable (fun k => ∫ t in x..y, f k t) := by
    have hd := (Summable.mul_left y htaily).sub (Summable.mul_left x htailx)
    have hn := hd.neg
    exact hn.congr fun k => by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hterm k]
      simp
  have hswap := intervalIntegral_tsum_of_nonneg hxy hint hnonneg hsumInt
  have hxbase : suzukiLayer 1 2 1 x = 0 :=
    suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num; exact hx)
  have hybase : suzukiLayer 1 2 1 y = 0 :=
    suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num; exact hy)
  have hxtail :
      (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) x) =
        ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1) + 1) x := by
    have h := hxsum.sum_add_tsum_nat_add 1
    simpa [hxbase, Nat.add_comm] using h.symm
  have hytail :
      (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) y) =
        ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1) + 1) y := by
    have h := hysum.sum_add_tsum_nat_add 1
    simpa [hybase, Nat.add_comm] using h.symm
  calc
    y * suzukiProposition118SourceTPlus y -
        x * suzukiProposition118SourceTPlus x =
        ∑' k, (y * suzukiLayer 1 2 (2 * (k + 1) + 1) y -
          x * suzukiLayer 1 2 (2 * (k + 1) + 1) x) := by
      rw [suzukiProposition118SourceTPlus, suzukiProposition118SourceTPlus]
      rw [hytail, hxtail]
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (Summable.mul_left y htaily).tsum_sub (Summable.mul_left x htailx)]
    _ = ∑' k, -(∫ t in x..y, f k t) := by
      apply tsum_congr
      intro k
      simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using hterm k
    _ = -(∑' k, ∫ t in x..y, f k t) := tsum_neg
    _ = -(∫ t in x..y, ∑' k, f k t) := by rw [hswap]
    _ = -(∫ t in x..y, suzukiProposition118SourceTMinus (t - 1)) := by
      simp [f, suzukiProposition118SourceTMinus]
