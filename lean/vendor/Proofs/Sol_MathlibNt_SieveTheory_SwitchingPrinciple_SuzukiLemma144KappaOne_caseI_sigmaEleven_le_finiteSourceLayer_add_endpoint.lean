/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint`, Prove2Me theorem 63952c98-b322-56f1-a058-d88427a9a52e
  https://prove2.me/theorems/63952c98-b322-56f1-a058-d88427a9a52e
Submission 693b4622-6402-468c-a728-721c49d303b9 by bm,
  submitted 2026-12-23 07:40 UTC, accepted 2026-12-23 07:41 UTC.
Statement by bm, published 2026-12-23 07:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint`;
  38 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87DimensionOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87Finite_5132f965aef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import Theorems.Thm_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_sigma11_finiteSourceLayer_lemma8_7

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
private theorem continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (layer β n) (parityDomain β n) :=
  (regular hβ n).continuous.mono (parityDomain_subset_closedDomain β n)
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
/-- Proposition 9.2(ii), continuity on the exact parity domain, for κ=1. -/
private theorem suzukiLayer_one_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (suzukiLayer 1 β n) (suzukiParityDomainOne β n) := by
  exact (KappaOneModel.continuousOn_parityDomain hβ n).congr
    (fun s _ => (KappaOneModel.layer_eq_suzukiLayer β n s).symm)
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
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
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
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
/-- Exact index shift: the `(9.2)` recursion integrand for the `T_N` source
indices is precisely `T_{N-1}(t-1)`. -/
private theorem finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    finiteSourceRecursionIntegrand β N t =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold finiteSourceRecursionIntegrand finiteSourceRecursionIndices
    finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor
    · omega
    · omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨n - 1, ?_, ?_⟩
    · constructor <;> omega
    · omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1
/-- The main integral in the specialized Lemma 8.7 is exactly the aggregate
continuous-recursion increment: every summand is one predecessor integrand from
source equation `(9.2)`. -/
private theorem integral_finiteSourceLayer_shift_eq_recursionIntegrand
    (β : ℝ) (N : ℕ) (τ σ : ℝ) :
    (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) =
      ∫ t in τ..σ, finiteSourceRecursionIntegrand β N t := by
  apply intervalIntegral.integral_congr
  intro t _
  exact (finiteSourceRecursionIntegrand_eq β N t).symm
/-- Each term selected in the aggregate recursion integrand is literally the
normalized predecessor occurring on the right side of source equation `(9.2)`. -/
private theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn
private theorem one_step
    {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hsdom : s ∈ KappaOneModel.parityDomain β n)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
    (1 / s) * (∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
      suzukiLayer 1 β n s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let f : ℝ → ℝ := fun t => suzukiLayer 1 β (k + 1) (t - 1)
  let a : ℝ := recursionLower β s (k + 2)
  let b : ℝ := β + (k + 2 : ℕ)
  have hspos : 0 < s := KappaOneModel.closedDomain_pos hβ
    (KappaOneModel.parityDomain_subset_closedDomain β (k + 2) hsdom)
  have hpred : k + 2 - 1 = k + 1 := by omega
  rw [hpred] at hτdom
  have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
    unfold KappaOneModel.parityDomain at hτdom
    by_cases hp : (k + 2) % 2 = 1
    · have hprev : (k + 1) % 2 = 0 := by omega
      simp [hprev] at hτdom
      simp [KappaOneModel.eps, hp]
      linarith
    · have hp0 : (k + 2) % 2 = 0 := by omega
      have hprev : (k + 1) % 2 = 1 := by omega
      simp [hprev] at hτdom
      simp [KappaOneModel.eps, hp0]
      linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    exact (KappaOneModel.lower_mem β s (k + 2)).2
  have hthra : β + KappaOneModel.eps (k + 2) ≤ a := by
    dsimp [a]
    exact (KappaOneModel.lower_mem β s (k + 2)).1
  have haτ : a ≤ τ := by
    dsimp [a]
    calc
      recursionLower β s (k + 2) ≤ max s (β + KappaOneModel.eps (k + 2)) :=
        min_le_left _ _
      _ ≤ τ := max_le hsτ hthreshold
  have hmodelcont : ContinuousOn
      (fun t : ℝ => KappaOneModel.layer β (k + 1) (t - 1))
      (Set.Icc a (max b σ)) := by
    apply (KappaOneModel.regular hβ (k + 1)).continuous.comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact KappaOneModel.shifted_mem_previous (hthra.trans ht.1)
  have hfcont : ContinuousOn f (Set.Icc a (max b σ)) := by
    apply hmodelcont.congr
    intro t ht
    exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm
  have hfnonneg : ∀ t ∈ Set.Icc a (max b σ), 0 ≤ f t := by
    intro t ht
    rw [show f t = KappaOneModel.layer β (k + 1) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm]
    exact (KappaOneModel.regular hβ (k + 1)).nonneg _
      (KappaOneModel.shifted_mem_previous (hthra.trans ht.1))
  have hfullint : IntervalIntegrable f MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfcont.mono (Set.Icc_subset_Icc_right (le_max_left _ _))
  have hrhs_nonneg : 0 ≤ suzukiLayer 1 β (k + 2) s := by
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    exact KappaOneModel.nonneg_on_parityDomain hβ (k + 2) s hsdom
  by_cases hτb : τ ≤ b
  · have hmain : (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := by
      by_cases hσb : σ ≤ b
      · apply intervalIntegral.integral_mono_interval haτ hτσ hσb
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          apply hfnonneg t
          exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
        · exact hfullint
      · have hbσ : b ≤ σ := le_of_not_ge hσb
        have hτb_int : IntervalIntegrable f MeasureTheory.volume τ b := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hτb]
          exact hfcont.mono (by
            intro t ht
            exact ⟨haτ.trans ht.1, ht.2.trans (le_max_left _ _)⟩)
        have hbσ_int : IntervalIntegrable f MeasureTheory.volume b σ := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hbσ]
          exact hfcont.mono (by
            intro t ht
            exact ⟨hab.trans ht.1, ht.2.trans (le_max_right _ _)⟩)
        have hsuffix : (∫ t in b..σ, f t) = 0 := by
          calc
            (∫ t in b..σ, f t) = ∫ _t in b..σ, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              rw [Set.uIcc_of_le hbσ]
              intro t ht
              dsimp [f, b]
              apply suzukiLayer_eq_zero_of_le
              have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
                push_cast
                ring
              dsimp [b] at ht
              rw [hcast] at ht
              linarith [ht.1]
            _ = 0 := intervalIntegral.integral_zero
        rw [← intervalIntegral.integral_add_adjacent_intervals hτb_int hbσ_int,
          hsuffix, add_zero]
        apply intervalIntegral.integral_mono_interval haτ hτb le_rfl
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          apply hfnonneg t
          exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
        · exact hfullint
    have hraw : (∫ t in τ..σ, f t) ≤ suzukiLayerNumerator 1 β (k + 2) s := by
      calc
        (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := hmain
        _ = suzukiLayerNumerator 1 β (k + 2) s := by
          symm
          simpa [a, b, f] using
            suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s (by omega : 2 ≤ k + 2)
    have hscale := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ 1 / s)
    rw [← rpow_mul_suzukiLayer 1 β (k + 2) hspos] at hscale
    simpa [f, one_div, hspos.ne'] using hscale
  · have hbτ : b ≤ τ := le_of_not_ge hτb
    have hzero : (∫ t in τ..σ, f t) = 0 := by
      calc
        (∫ t in τ..σ, f t) = ∫ _t in τ..σ, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hτσ]
          intro t ht
          dsimp [f, b] at hbτ ⊢
          apply suzukiLayer_eq_zero_of_le
          have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            ring
          rw [hcast] at hbτ
          linarith [ht.1]
        _ = 0 := intervalIntegral.integral_zero
    rw [hpred]
    rw [show (∫ t in τ..σ, suzukiLayer 1 β (k + 1) (t - 1)) = 0 by
      simpa [f] using hzero, mul_zero]
    exact hrhs_nonneg
/-- The exact Suzuki parity domain is closed under increasing its real argument. -/
private theorem parityDomain_upperClosed {β : ℝ} {m : ℕ} :
    ∀ {x y : ℝ}, x ∈ KappaOneModel.parityDomain β m → x ≤ y →
      y ∈ KappaOneModel.parityDomain β m := by
  intro x y hx hxy
  by_cases hpar : m % 2 = 1
  · simp [KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · simp [KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans hxy
/-- The truncated middle-range recursion integral is bounded by the full finite
source layer.  Equality need not hold when the lower endpoint is larger than
`s` or when the upper endpoint truncates source support. -/
private theorem Sigma11FiniteLayerMajorization
    {β s τ σ : ℝ} {N : ℕ} (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
    (1 / s) *
        (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      finiteSourceLayer 1 β N s := by
  classical
  rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
  unfold finiteSourceRecursionIntegrand
  have hint : ∀ n ∈ finiteSourceRecursionIndices N,
      IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
        MeasureTheory.volume τ σ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
    have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
    have hdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1) := by
      simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hτσ]
    apply (suzukiLayer_one_continuousOn_parityDomain hβ (n - 1)).comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    have hm := parityDomain_upperClosed hdom (sub_le_sub_right ht.1 1)
    simpa using hm
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  calc
    (∑ n ∈ finiteSourceRecursionIndices N,
        (1 / s) * ∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
        ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β n s := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnmem := Finset.mem_Icc.mp hn'.1
      have hnpar : n % 2 = N % 2 := hn'.2
      have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
      apply one_step hβ hnmem.1
      · simpa [KappaOneModel.parityDomain, hnpar] using hsdom
      · simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
      · exact hsτ
      · exact hτσ
    _ ≤ finiteSourceLayer 1 β N s := by
      unfold finiteSourceRecursionIndices finiteSourceLayer
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      · intro n hn hnnot
        have hn' := Finset.mem_filter.mp hn
        have hndom : s ∈ KappaOneModel.parityDomain β n := by
          simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
        rw [← KappaOneModel.layer_eq_suzukiLayer]
        exact KappaOneModel.nonneg_on_parityDomain hβ n s hndom
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
private theorem suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler
    (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
    suzukiVProduct S z * suzukiLocalRatio S (p : ℝ) z = sourceDiscreteEuler S p := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => q < p)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hA : B.filter (fun q => q < p) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hqP, hqp⟩
      have hqr : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      exact ⟨⟨hqP, hqr.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q => ¬ q < p) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqP, hqz⟩, hnqp⟩
      have hpq : p ≤ q := Nat.le_of_not_gt hnqp
      exact ⟨hqP, (by exact_mod_cast hpq), hqz⟩
    · rintro ⟨hqP, hpq, hqz⟩
      have hpq' : p ≤ q := by exact_mod_cast hpq
      exact ⟨⟨hqP, hqz⟩, Nat.not_lt_of_ge hpq'⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q => q < p)
      (fun q => 1 - S.nu q)).symm
  have hCne : (∏ q ∈ C, (1 - S.nu q)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqP : q ∈ S.prodPrimes.primeFactors := by
      exact (Finset.mem_filter.mp hq).1
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqP
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hqP).2.1
    exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime q hqprime hqdiv))
  unfold suzukiVProduct suzukiLocalRatio sourceDiscreteEuler suzukiSupportedBelow
  change (∏ q ∈ B, (1 - S.nu q)) *
      (∏ q ∈ C, (1 - S.nu q)⁻¹) = ∏ q ∈ A, (1 - S.nu q)
  rw [Finset.prod_inv_distrib, hpartition, mul_assoc, mul_inv_cancel₀ hCne, mul_one]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
/-- Exact identification of the main term `Σ₁₁` from equation (14.10) with
Suzuki's genuine Lemma-8.7 middle-range prime sum.

The finite carrier is the supported set below the natural cutoff `znat`.
The hypothesis `v ≤ znat` makes this support restriction redundant on the
middle range `w ≤ p < v`.  Termwise, positivity of `V(znat)` allows the
normalization `V(p) / V(znat)` to be identified with the exact Euler suffix
over `p ≤ q < znat`; no abstract ratio hypothesis is used. -/
private theorem sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
    (S : BoundingSieve) (β σ τ w v : ℝ) (N D znat : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvz : v ≤ (znat : ℝ)) :
    sigmaEleven (suzukiSupportedBelow S znat) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S znat)
        β N D σ τ =
      suzukiVProduct S znat *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (znat : ℝ)
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  classical
  have hcarrier :
      sigmaOneCarrier (suzukiSupportedBelow S znat) D σ τ =
        S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
    ext p
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
    rw [← hw, ← hv]
    constructor
    · rintro ⟨⟨hpS, _hpz⟩, hpw, hpv⟩
      exact ⟨hpS, hpw, hpv⟩
    · rintro ⟨hpS, hpw, hpv⟩
      have hpzR : (p : ℝ) < (znat : ℝ) := hpv.trans_le hvz
      have hpz : p < znat := by exact_mod_cast hpzR
      exact ⟨⟨hpS, hpz⟩, hpw, hpv⟩
  unfold sigmaEleven suzukiLemmaEightSevenPrimeSum
  rw [hcarrier]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpz : (p : ℝ) < (znat : ℝ) := hp'.2.2.trans_le hvz
  have hprod :
      suzukiVProduct S znat * suzukiLocalRatio S (p : ℝ) (znat : ℝ) =
        suzukiVProduct S p := by
    rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]
    unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
    congr 1
    ext q
    simp
  have hratio :
      suzukiVProduct S p / suzukiVProduct S znat =
        suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
    apply (div_eq_iff (ne_of_gt (suzukiVProduct_pos S znat))).2
    simpa [mul_comm] using hprod.symm
  have hsuffix :
      (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (znat : ℝ)),
        (1 - S.nu q)⁻¹) =
        suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
    unfold suzukiLocalRatio
    congr 2
    ext q
    simp
  simp only
  rw [mul_div_assoc, hratio, hsuffix]
  rfl
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
open SuzukiLemma144Equation1410
set_option maxHeartbeats 1200000
/-- Equation (14.11), with the finite Euler quotient expanded into the exact
Lemma-8.7 suffix.  The upper prime carrier is `v`; `z` remains the independent
Euler-product cutoff. -/
private theorem sigmaEleven_eq_lemmaEightSevenPrimeSum
    (S : BoundingSieve) (β σ τ w v : ℝ) (N D z : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvz : v ≤ (z : ℝ)) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ =
      suzukiVProduct S z *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ)
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  exact SuzukiLemma144Equation1410.sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
    S β σ τ w v N D z hw hv hvz
/-- Strict finite carriers, Euler products, and Lemma-8.7 suffixes are unchanged
when the real cutoff is replaced by its natural ceiling. -/
private theorem sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    (S : BoundingSieve) (β σ τ w v r : ℝ) (N D z : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvr : v ≤ r) (hz : z = ⌈r⌉₊) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ =
      suzukiVProduct S z *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  have hrz : r ≤ (z : ℝ) :=
    (Nat.le_ceil r).trans_eq (congrArg Nat.cast hz).symm
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum S β σ τ w v N D z hw hv
    (hvr.trans hrz)]
  apply congrArg (fun x : ℝ => suzukiVProduct S z * x)
  classical
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  have hcarrier :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
        S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < r) := by
    ext q
    simp only [Finset.mem_filter]
    rw [Nat.cast_lt, hz, Nat.lt_ceil]
  rw [hcarrier]
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
open SuzukiLemma144Equation1410
set_option maxHeartbeats 1200000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {β s τ σ K : ℝ} {N D z : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ ≤
      suzukiVProduct S z * finiteSourceLayer 1 β N s +
        suzukiVProduct S z *
          ((6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / τ)
  let r : ℝ := (D : ℝ) ^ (1 / s)
  have h87 := sigma11_finiteSourceLayer_lemma8_7
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
    hβ hτdom hτσ hD hroot2 hv2 hw2 hwv hvroot rfl rfl rfl hK hlocal
  have hmain := Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ
  have hprime := h87.trans (add_le_add hmain le_rfl)
  have hscale := mul_le_mul_of_nonneg_left hprime (suzukiVProduct_pos S z).le
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    S β σ τ w v r N D z rfl rfl hvroot (by simpa [r] using hz)]
  simpa only [w, mul_add, mul_assoc] using hscale
