/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport`, Prove2Me theorem 26950d9a-7784-58c1-aebc-d65e45d44616
  https://prove2.me/theorems/26950d9a-7784-58c1-aebc-d65e45d44616
Submission 8a505048-e2ef-46da-adab-54cf47e09312 by bm,
  submitted 2026-12-23 07:40 UTC, accepted 2026-12-23 07:40 UTC.
Statement by bm, published 2026-12-23 07:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport`;
  68 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseISourceRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87DimensionOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87Finite_5132f965aef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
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
import Theorems.Thm_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_sigma11_finiteSourceLayer_lemma8_7
import Theorems.Thm_MathlibNt_SieveTheory_sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed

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
open LinearSieve SwitchingPrinciple
/-- General upper support of the source-faithful layer. -/
private theorem suzukiSourceV_eq_zero_of_pow_le
    (S : BoundingSieve) {n D z : ℕ} (hn : 1 ≤ n) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  classical
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          norm_num at hzD
          apply sum_eq_zero
          intro p hp
          have hmem := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hmem.1).2
          have hp3z3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by norm_num)
          omega
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega)]
          apply sum_eq_zero
          intro p hp
          have hcarrier := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hcarrier.1).2
          have hDpow : D ≤ p ^ (n + 4) := by
            simpa [Nat.add_assoc] using hcarrier.2.1
          have hzD' : z ^ (n + 4) ≤ D := by
            simpa [Nat.add_assoc] using hzD
          have hpPow : p ^ (n + 4) < z ^ (n + 4) :=
            Nat.pow_lt_pow_left hpz (by omega)
          omega
/-- If the Lemma 7.1 lower outer cutoff fails, the recursively remaining
layer vanishes. -/
private theorem suzukiSourceV_inner_eq_zero_of_outer_lower_fails
    (S : BoundingSieve) {n D p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (hfail : ¬ D ≤ p ^ (n + 3)) :
    suzukiSourceV S n (D ⌈/⌉ p) p = 0 := by
  apply suzukiSourceV_eq_zero_of_pow_le S hn
  by_contra h
  have hceil : D ⌈/⌉ p ≤ p ^ (n + 2) := Nat.le_of_not_ge h
  have hDmul : D ≤ p * p ^ (n + 2) :=
    (ceilDiv_le_iff_le_mul hp).1 hceil
  have hpow : p * p ^ (n + 2) = p ^ (n + 3) := by ring
  apply hfail
  simpa [hpow] using hDmul
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
/-- A natural ceiling is exactly the natural cutoff representing the strict real
inequality `p < y`. -/
private theorem suzukiSupportedBelow_ceil_real
    (S : BoundingSieve) (y : ℝ) :
    suzukiSupportedBelow S ⌈y⌉₊ =
      S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) := by
  ext p
  simp [suzukiSupportedBelow, Nat.lt_ceil]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- A source layer can be extended from its literal outer carrier to every
supported outer prime when the odd cubic cutoff is known pointwise.  Terms
failing the lower cutoff vanish by source support, so no global `z^n ≤ D`
condition is needed. -/
private theorem suzukiSourceV_eq_recurrence_of_supported_cube
    (S : BoundingSieve) {n D z : ℕ} (hn : 2 ≤ n)
    (hcube : Odd n → ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
    suzukiSourceV S n D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S (n - 1) (D ⌈/⌉ p) p := by
  classical
  have hpred : 0 < n - 1 := by omega
  have hnrepr : n - 1 + 1 = n := by omega
  rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred]
  apply sum_subset
  · intro p hp
    exact (mem_filter.mp hp).1
  · intro p hpfull hpsource
    have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hpfull).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hp0 : 0 < p := hpprime.pos
    have hnotPred : ¬ (D ≤ p ^ ((n - 1 + 1) + 2) ∧
        (Odd (n - 1 + 1) → p ^ 3 < D)) := by
      intro hpreds
      apply hpsource
      exact mem_filter.mpr ⟨hpfull, hpreds⟩
    have hlowerFail : ¬ D ≤ p ^ (n + 2) := by
      intro hlower
      apply hnotPred
      refine ⟨?_, ?_⟩
      · simpa [hnrepr] using hlower
      · intro hnodd
        exact hcube (by simpa [hnrepr] using hnodd) p hpfull
    have hzero : suzukiSourceV S (n - 1) (D ⌈/⌉ p) p = 0 := by
      apply suzukiSourceV_inner_eq_zero_of_outer_lower_fails S (by omega) hp0
      simpa [show n - 1 + 3 = n + 2 by omega] using hlowerFail
    rw [hzero, mul_zero]
/-- For odd `N`, the selected source indices are the base index one together
with successors of all predecessor-parity indices. -/
private theorem sourceParityIndices_odd_eq_insert_image_pred
    {N : ℕ} (hN : Odd N) :
    sourceParityIndices N =
      insert 1 ((sourceParityIndices (N - 1)).image (fun m => m + 1)) := by
  classical
  ext n
  simp only [sourceParityIndices, mem_filter, mem_Icc, mem_insert, mem_image]
  have hN1 : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hpar⟩
    by_cases hn : n = 1
    · exact Or.inl hn
    · right
      refine ⟨n - 1, ?_, by omega⟩
      constructor
      · constructor <;> omega
      · have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
        omega
  · rintro (rfl | ⟨m, ⟨⟨hm1, hmN⟩, hmpar⟩, rfl⟩)
    · exact ⟨⟨le_rfl, hN1⟩, by simpa using (Nat.odd_iff.mp hN).symm⟩
    · constructor
      · constructor <;> omega
      · have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
        omega
/-- Direct source-faithful parity recurrence at an odd endpoint.  It expands
`suzukiSourceV` itself and retains source layers on the right; it never passes
through `section14ExtendedT`. -/
private theorem suzukiSourceParitySum_recurrence_of_odd_of_supported_cube
    (S : BoundingSieve) {N D z : ℕ} (hN : Odd N)
    (hcube : ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      ∑ p ∈ suzukiSupportedBelow S z, S.nu p *
        (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p) := by
  classical
  rw [sourceParityIndices_odd_eq_insert_image_pred hN, sum_insert]
  · have hbase : suzukiSourceV S 1 D z = 0 := by
      rw [suzukiSourceV_one]
      apply sum_eq_zero
      intro p hp
      have hpfull : p ∈ suzukiSupportedBelow S z := (mem_filter.mp hp).1
      exact False.elim ((Nat.not_lt_of_ge (mem_filter.mp hp).2) (hcube p hpfull))
    rw [hbase, zero_add]
    rw [sum_image]
    · apply Eq.trans (sum_congr rfl (fun n hn =>
        suzukiSourceV_eq_recurrence_of_supported_cube S (by
          simp only [sourceParityIndices, mem_filter, mem_Icc] at hn
          omega) (fun _ p hp => hcube p hp)))
      rw [sum_comm]
      simp_rw [mul_sum, Nat.add_sub_cancel]
    · intro a ha b hb hab
      exact Nat.add_right_cancel hab
  · simp only [mem_image]
    rintro ⟨m, hm, h⟩
    simp only [sourceParityIndices, mem_filter, mem_Icc] at hm
    omega
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
/-- For Case I, the finite-`D` correction in `τ` is inactive once its
reciprocal denominator is at least `1/β`. -/
private theorem caseITau_eq_s_of_beta_le
    {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s)
    (hDcorr : 1 / β ≤ 1 - Real.log 2 / Real.log D) :
    caseITau D s = s := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hden : 0 < 1 - Real.log 2 / Real.log D :=
    (div_pos (by norm_num) hβ0).trans_le hDcorr
  rw [caseITau, max_eq_left]
  exact ((inv_le_comm₀ hden hβ0).2 (by simpa [one_div] using hDcorr)).trans hβs
/-- A logarithmic threshold stated directly in `D` implies the correction
condition above.  This is the source-relevant explicit large-`D` form. -/
private theorem caseITau_eq_s_of_log_threshold
    {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s) (hD : 1 < D)
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log D) :
    caseITau D s = s := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlog2 : Real.log 2 ≤ ((β - 1) * Real.log D) / β := by
    rw [le_div_iff₀ hβ0]
    simpa [mul_comm] using hDlarge
  have hratio : Real.log 2 / Real.log D ≤ (β - 1) / β := by
    rw [div_le_iff₀ hlogD]
    calc
      Real.log 2 ≤ ((β - 1) * Real.log D) / β := hlog2
      _ = ((β - 1) / β) * Real.log D := by ring
  apply caseITau_eq_s_of_beta_le hβ hβs
  have hid : (β - 1) / β = 1 - 1 / β := by
    field_simp [ne_of_gt hβ0]
  rw [hid] at hratio
  linarith
/-- The endpoint parameter `s'=σ` lies in Claim 14.5's already-closed regime
by the second alternative `σ ≤ s'`; no induction hypothesis is involved. -/
private theorem claim14_5_sigma_endpoint_regime
    {β D σ C1 K ΘK : ℝ} (hβσ : β ≤ σ) :
    Claim14_5Regime β D σ C1 K ΘK σ :=
  ⟨hβσ, Or.inr le_rfl⟩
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
/-- Full closure criterion.  The finite source layer and the error envelope
must both be antitone across the ceiling displacement (or otherwise satisfy the
two displayed pointwise inequalities).  Without `hError`, only
`naturalCeilContract_to_perturbed` is available. -/
private theorem naturalCeilContract_to_sourceCoordinate
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hV : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ V p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier support D σ τ,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSource : ∀ p ∈ sigmaOneCarrier support D σ τ,
      finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p))
    (hError : ∀ p ∈ sigmaOneCarrier support D σ τ,
      E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) ≤
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract support T V E β C K Δ N D σ τ) :
    PointwiseInductionContract support T V E β C K Δ N D σ τ := by
  intro p hp
  calc
    T (N - 1) (D ⌈/⌉ p) p ≤
        V p *
          (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
            C * Real.exp (Real.sqrt K) *
              E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := hIH p hp
    _ ≤ V p *
          (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
            C * Real.exp (Real.sqrt K) *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := by
      apply mul_le_mul_of_nonneg_left _ (hV p hp)
      apply add_le_add (hSource p hp)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hlog p hp) _)
      exact mul_le_mul_of_nonneg_left (hError p hp)
        (mul_nonneg hC (Real.exp_nonneg _))
/-- Equation (14.10), as a pure finite assembly theorem.  It uses only the
pointwise induction contract, nonnegativity of the outer weights, and the
nonvanishing of the normalizing Euler product.  In particular it does not
assume or prove either endpoint bound for `Σ₁₁` or `Σ₁₂`. -/
private theorem equation14_10_finset_assembly
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (T : ℕ → ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hVz : Vz ≠ 0)
    (homega : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ omega p)
    (hIH : PointwiseInductionContract support T V E β C K Δ N D σ τ) :
    sigmaOne support omega T N D σ τ ≤
      sigmaEleven support omega V Vz β N D σ τ +
        sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaOne sigmaEleven sigmaTwelve
  calc
    (∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p * T (N - 1) (D ⌈/⌉ p) p) ≤
      ∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p *
          (V p *
            (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
              C * Real.exp (Real.sqrt K) *
                E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                  (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hIH p hp) (homega p hp)
    _ = Vz *
          (∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)) +
        C * Real.exp (Real.sqrt K) * Vz *
          ∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      field_simp
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
/-- Source-correct `Σ₁₁` middle-range assembly.  Lemma 8.7 is used only on
`w ≤ p < v`, with `H(t)=T_{N-1}(t-1)`.  Proposition 9.3 supplies all analytic
conditions, while the source recursion bounds the truncated main integral by
`T_N(s)`.  No equality is asserted: it generally fails when `τ > s` or when
`σ` truncates the source support. -/
private theorem sigma11_middle_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      finiteSourceLayer 1 β N s +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  have h87 := sigma11_finiteSourceLayer_lemma8_7
    hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal
  exact h87.trans (add_le_add
    (Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ) le_rfl)
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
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
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
/-- Restricting a support to primes below `z` does not change the middle
carrier when its upper cutoff is at most `z`. -/
private theorem sigmaOneCarrier_filter_lt_eq
    (support : Finset ℕ) {D z : ℕ} {σ τ : ℝ}
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaOneCarrier (support.filter fun p => p < z) D σ τ =
      sigmaOneCarrier support D σ τ := by
  ext p
  simp only [sigmaOneCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, hlow, hupp⟩
    exact ⟨hp, hlow, hupp⟩
  · rintro ⟨hp, hlow, hupp⟩
    refine ⟨⟨hp, ?_⟩, hlow, hupp⟩
    exact_mod_cast hupp.trans_le hvz
/-- `sigmaTwelve` is exactly unchanged when its full support is replaced by
that support cut off below `z`, provided the middle upper cutoff lies below
`z`.  This is equality, not merely monotonicity. -/
private theorem sigmaTwelve_filter_lt_eq
    (support : Finset ℕ) (omega V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (support.filter fun p => p < z) omega V E
        Vz C K Δ N D σ τ =
      sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaTwelve
  rw [sigmaOneCarrier_filter_lt_eq support hvz]
/-- Exact supported/full `sigmaTwelve` equality for a bounding sieve.  The
left support is definitionally the finite set used by `suzukiSupportedBelow`. -/
private theorem sigmaTwelve_supportedBelow_eq_full
    (S : BoundingSieve) (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (S.prodPrimes.primeFactors.filter fun p => p < z)
        S.nu V E Vz C K Δ N D σ τ =
      sigmaTwelve S.prodPrimes.primeFactors S.nu V E
        Vz C K Δ N D σ τ :=
  sigmaTwelve_filter_lt_eq S.prodPrimes.primeFactors S.nu V E
    Vz C K Δ N D z σ τ hvz
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- At `s = β+1`, the finite correction in `caseITau` is inactive under the
same explicit large-`D` logarithmic threshold as in Case I. -/
private theorem caseITau_eq_beta_add_one_of_log_threshold
    {β D : ℝ} (hβ : 1 < β) (hD : 1 < D)
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log D) :
    caseITau D (β + 1) = β + 1 :=
  caseITau_eq_s_of_log_threshold hβ (by linarith) hD hDlarge
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Integer cutoffs below a natural ceiling have exactly the same carrier as the
strict real cutoff. -/
private theorem nat_lt_of_eq_ceil_iff {x : ℝ} {z p : ℕ} (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]
end MathlibNt.SieveTheory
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
/-- Suzuki's finite Euler product is literally invariant under natural-ceiling
transport of any positive real cutoff. -/
private theorem suzukiVProduct_natCeil_eq_power
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]
/-- Every Euler suffix carrier is exactly invariant under natural-ceiling
transport. -/
private theorem suzukiSuffixCarrier_natCeil_eq_power
    (S : BoundingSieve) (p : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
      S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x) := by
  ext q
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]
/-- A positive natural base has a positive real `1/s` power cutoff, for every
real power parameter `s`. -/
private theorem natCast_rpow_one_div_pos {D : ℕ} (hD : 0 < D) (s : ℝ) :
    0 < (D : ℝ) ^ (1 / s) := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Closed-endpoint rounded version of the concrete middle provider.  The
natural ceiling transports the strict carrier exactly, while the `Σ₁₂` input
allows equality at its lower endpoint. -/
private theorem sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β C K d Δ s τ σ : ℝ} {N D z : ℕ}
    (hH : Section13HatContract H β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ)) (_hz2 : 2 ≤ (z : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hτerr : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ +
      sigmaTwelve S.prodPrimes.primeFactors S.nu
        (fun p => suzukiVProduct S p)
        (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
        (suzukiVProduct S z) C K Δ N D σ τ ≤
      suzukiVProduct S z *
        (finiteSourceLayer 1 β N s +
          (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) +
      C * Real.exp (Real.sqrt K) * suzukiVProduct S z *
        (Real.log (D : ℝ)) ^ (-Δ) *
        ((1 / s) * (∫ t in τ..σ,
            qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
          (6 * K ^ 2 *
              qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
  classical
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / τ)
  let r : ℝ := (D : ℝ) ^ (1 / s)
  have hDnat : 0 < D := by
    exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hr : 0 < r := by
    exact natCast_rpow_one_div_pos hDnat s
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S r :=
    suzukiVProduct_natCeil_eq_power S hr (by simpa [r] using hzceil)
  have hPrime : ∀ F : ℝ → ℝ,
      suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ) F =
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r F := by
    intro F
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    rw [suzukiSuffixCarrier_natCeil_eq_power S p hr
      (by simpa [r] using hzceil)]
  have h11 := sigma11_middle_le_finiteSourceLayer_add_endpoint
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
    hH.beta_gt_one hsdom hτdom hsτ hτσ hD hroot2 hv2 hw2 hwv hvroot
    rfl rfl rfl hK hlocal
  have h11scaled := mul_le_mul_of_nonneg_left h11
    (suzukiVProduct_pos S r).le
  have h11final :
      sigmaEleven (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S p) (suzukiVProduct S z)
          β N D σ τ ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 β N s +
            (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
              Real.log w) * (τ / s)) := by
    have hrz : r ≤ (z : ℝ) :=
      (Nat.le_ceil r).trans_eq (congrArg Nat.cast hzceil).symm
    rw [sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum S β σ τ w v N D z rfl rfl
      (hvroot.trans hrz)]
    rw [hPrime, hVz]
    exact h11scaled
  have h12final :=
    sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
      (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
      (w := w) (v := v) (s := s) (τ := τ) (σ := σ)
      (N := N) (D := D) (znat := z)
      hH hD hv2 hw2 hwv hvroot hzceil rfl rfl hτerr hτσ hK hlocal hii
      hC hΔ (by simpa [w, v] using hCeil) (by simpa [w, v] using hT)
      (by simpa [w, v] using h1413)
  simpa only [w, mul_assoc] using add_le_add h11final h12final
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y : ℕ} {β σ C C1 K ΘK Δ d B0 : ℝ}
    (hH : Section13HatContract H β)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (β + 1))⌉₊)
    (_hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (hβ1σ : β + 1 ≤ σ)
    (hD : 1 < (D : ℝ))
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (β + 1)))
    (hy2 : 2 ≤ (y : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (β + 1)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime β (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ (β + 1),
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ (β + 1),
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      β C K Δ N D σ (β + 1))
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ β + 1)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ : 0 ≤ Δ)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
      B0 +
        (suzukiVProduct S y *
            (finiteSourceLayer 1 β N (β + 1) +
              (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) β /
                Real.log ((D : ℝ) ^ (1 / σ))) * ((β + 1) / (β + 1))) +
          C * Real.exp (Real.sqrt K) * suzukiVProduct S y *
            (Real.log (D : ℝ)) ^ (-Δ) *
            ((1 / (β + 1)) * (∫ t in (β + 1)..σ,
                qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
              (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
                  (D : ℝ) d Δ (β + 1) /
                Real.log ((D : ℝ) ^ (1 / σ))) *
                  ((β + 1) / (β + 1)))) := by
  classical
  let s : ℝ := β + 1
  let r : ℝ := (D : ℝ) ^ (1 / s)
  let support := suzukiSupportedBelow S y
  let Tsrc : ℕ → ℕ → ℕ → ℝ := fun n D' p =>
    ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p
  have hτ : caseITau (D : ℝ) s = s :=
    caseITau_eq_beta_add_one_of_log_threshold hH.beta_gt_one hD hDlarge
  have hry : r ≤ (y : ℝ) :=
    (Nat.le_ceil r).trans_eq (congrArg Nat.cast hyceil).symm
  have hsdom : s ∈ KappaOneModel.parityDomain β N := by
    simp only [KappaOneModel.parityDomain, Nat.odd_iff.mp hN, if_pos, Set.mem_Ioi]
    dsimp [s]
    linarith
  have hNm1mod : (N - 1) % 2 = 0 := by
    have hmod := Nat.odd_iff.mp hN
    omega
  have hsm1dom : s - 1 ∈ KappaOneModel.parityDomain β (N - 1) := by
    simp [KappaOneModel.parityDomain, hNm1mod, s]

  -- The middle carrier already contains both real endpoint inequalities.
  have hSource : ∀ p ∈ sigmaOneCarrier support D σ s,
      finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpSupport, hpw, hpr⟩
    have hceil := hCeilFull p (Finset.mem_filter.mp hpSupport).1 hpw hpr
    exact finiteSourceLayer_recursive_le_inherited hH.beta_gt_one (N - 1) D p
      hceil.1 hceil.2 (hSourceDomain p hp).1 (hSourceDomain p hp).2
  have hIHsource := naturalCeilContract_to_sourceCoordinate support Tsrc
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    β C K Δ N D σ s (fun p _ => (suzukiVProduct_pos S (p : ℝ)).le)
    hC hlog hSource hErrorTransport hIH
  have h14 := equation14_10_finset_assembly support S.nu
    (fun p => suzukiVProduct S p) Tsrc
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S y) β C K Δ N D σ s
    (ne_of_gt (suzukiVProduct_pos S y)) hnu hIHsource
  have hMiddle :=
    sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
      (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
      (s := s) (τ := s) (σ := σ) (N := N) (D := D) (z := y)
      hH hsdom hsm1dom le_rfl hβ1σ hD hy2 hroot2 hroot2 hw2
      hwy le_rfl hyceil hErrorThreshold hK hlocal hClaim14_6_ii hC hΔ
      hCeilFull hT hClaim14_13
  -- Transport the carrier, rather than restating the entire middle bound.
  rw [← sigmaTwelve_supportedBelow_eq_full S
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S y) C K Δ N D y σ s hry] at hMiddle

  -- Split once at the lower cutoff; natural ceiling preserves strict cutoffs.
  have hLow : support.filter (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
      suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊ := by
    dsimp [support]
    rw [hyceil, suzukiSupportedBelow_ceil_real, suzukiSupportedBelow_ceil_real,
      Finset.filter_filter]
    exact Finset.filter_congr fun p _ =>
      ⟨And.right, fun hp => ⟨hp.trans_le hwy, hp⟩⟩
  have hHigh : support.filter (fun p : ℕ => ¬ (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
      sigmaOneCarrier support D σ s := by
    apply Finset.filter_congr
    intro p hp
    have hpr := (nat_lt_of_eq_ceil_iff hyceil).mp (Finset.mem_filter.mp hp).2
    exact ⟨fun hpw => ⟨le_of_not_gt hpw, hpr⟩, fun hpw => not_lt.mpr hpw.1⟩
  rw [suzukiSourceParitySum_recurrence_of_odd_of_supported_cube S hN hycube,
    ← Finset.sum_filter_add_sum_filter_not support
      (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)), hLow, hHigh]
  apply add_le_add (hEndpoint (claim14_5_sigma_endpoint_regime (by linarith)))
  change sigmaOne support S.nu Tsrc N D σ s ≤ _
  simpa [s] using h14.trans hMiddle
