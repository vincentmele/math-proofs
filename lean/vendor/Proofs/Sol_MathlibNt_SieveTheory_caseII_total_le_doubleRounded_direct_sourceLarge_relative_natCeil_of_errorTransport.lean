/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport`, Prove2Me theorem e9f324a7-1534-5bda-9a94-99f3d8039e5f
  https://prove2.me/theorems/e9f324a7-1534-5bda-9a94-99f3d8039e5f
Submission 2ddfab86-b341-4753-ad3d-62e4085c27e3 by bm,
  submitted 2026-12-23 07:43 UTC, accepted 2026-12-23 07:45 UTC.
Statement by bm, published 2026-12-23 07:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport`;
  77 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIIEndpointTransport
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIIExactRa_b834580875d2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIIPositiv_b11fc750a0cf
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim146Quantitative
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteAbel
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_3351379a332a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiRoundedEndpointTransport
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSourceCaseIICutoff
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
import Theorems.Thm_MathlibNt_SieveTheory_caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport

section
namespace MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators
/-- Exact finite-node Abel identity.  It is intentionally stated for the list
`w :: interior ++ [z]`, so the two boundary values remain exactly `g w` and
`g z`, even when `w,z : ℝ` are not integers. -/
private theorem finiteNodeAbel {α A : Type*} [CommRing A]
    (R g : α → A) (w z : α) (interior : List α) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) =
      R w * g w - R z * g z +
        finiteNodeVariationSum R g (w :: interior ++ [z]) := by
  induction interior generalizing w with
  | nil =>
      simp [finiteNodeAtomSum, finiteNodeVariationSum]
      ring
  | cons x xs ih =>
      simp only [List.cons_append]
      rw [finiteNodeAtomSum, finiteNodeVariationSum]
      have htail := ih x
      simp only [List.cons_append] at htail
      rw [htail]
      ring
end MathlibNt.SieveTheory.LinearSieve
end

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
end

section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 6000000
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
namespace Internal
end Internal
open Internal
/-- If `y` is the node immediately after a supported prime `p`, the successive
node atom is exactly Suzuki's source prime atom.  The hypotheses only express
that no supported prime lies strictly between these two nodes. -/
private theorem suzukiFiniteNodeAtom_eq_primeAtom
    (S : BoundingSieve) (z y : ℝ) (p : ℕ)
    (hp : p ∈ S.prodPrimes.primeFactors) (hpz : (p : ℝ) < z)
    (hpy : (p : ℝ) < y)
    (hgap : ∀ q ∈ S.prodPrimes.primeFactors,
      p < q → (q : ℝ) < y → False) :
    suzukiFiniteNodeAtom S z p y = suzukiFinitePrimeAtom S z p := by
  classical
  let tail := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => y ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hfilter :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) =
        insert p tail := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, tail]
    constructor
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        refine ⟨hq, ?_, hqz⟩
        have hpqNat : p ≤ q := by exact_mod_cast hpq
        have hpq' : p < q := lt_of_le_of_ne hpqNat (Ne.symm hqp)
        by_contra hqy
        exact hgap q hq hpq' (lt_of_not_ge hqy)
    · rintro (rfl | ⟨hq, hyq, hqz⟩)
      · exact ⟨hp, le_rfl, hpz⟩
      · exact ⟨hq, hpy.le.trans hyq, hqz⟩
  have hpnot : p ∉ tail := by
    simp [tail, not_le.mpr hpy]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
  have hden : 1 - S.nu p ≠ 0 :=
    ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hprime hpdiv))
  rw [suzukiFiniteNodeAtom, suzukiFinitePrimeAtom,
    suzukiLocalRatio, suzukiLocalRatio, hfilter,
    Finset.prod_insert hpnot]
  field_simp
  ring
@[simp] private theorem suzukiLocalRatio_self
    (S : BoundingSieve) (z : ℝ) :
    suzukiLocalRatio S z z = 1 := by
  have hempty :
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
    ext p
    simp
  rw [suzukiLocalRatio, hempty]
  simp
/-- Suzuki finite-node Abel summation.  Unlike a natural-interval version, its
boundary terms are exactly `g w` and `g z`.  The summands on the left are the
successive local-ratio (prime-jump) atoms. -/
private theorem suzukiFiniteNodeAbel
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
        (suzukiFiniteNodes S w z) =
      suzukiLocalRatio S w z * g w - g z +
        LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) := by
  rw [suzukiFiniteNodes, LinearSieve.finiteNodeAbel]
  simp only [suzukiLocalRatio_self, one_mul]
private lemma suzukiFiniteNodeAtomSum_eq
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) :
    suzukiFiniteNodeAtomSum S z g nodes =
      LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [suzukiFiniteNodeAtomSum, LinearSieve.finiteNodeAtomSum, suzukiFiniteNodeAtom,
            ih]
/-- The same specialization with the left side visibly written using Suzuki's
successive local-ratio atoms. -/
private theorem suzukiFiniteNodeAbel_atoms
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    suzukiFiniteNodeAtomSum S z g (suzukiFiniteNodes S w z) =
      suzukiLocalRatio S w z * g w - g z +
        LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) := by
  rw [suzukiFiniteNodeAtomSum_eq]
  exact suzukiFiniteNodeAbel S w z g
private theorem suzukiFiniteNodeAtomSum_tail_eq_primeSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (x : ℕ)
    (hx : x ∈ S.prodPrimes.primeFactors) (hxz : (x : ℝ) < z) :
    ∀ s : Finset ℕ,
      s = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) →
      suzukiFiniteNodeAtomSum S z g
          ((x : ℝ) :: (s.sort (· ≤ ·)).map (fun q : ℕ => (q : ℝ)) ++ [z]) =
        suzukiFinitePrimeAtom S z x * g x +
          ∑ q ∈ s, suzukiFinitePrimeAtom S z q * g q := by
  classical
  intro s
  revert x
  refine Finset.strongInductionOn s ?_
  intro s ih x hx hxz hs
  by_cases hne : s.Nonempty
  · let y : ℕ := s.min' hne
    have hy_mem : y ∈ s := Finset.min'_mem s hne
    have hy_data : y ∈ S.prodPrimes.primeFactors ∧
        (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < z := by
      rw [hs] at hy_mem
      exact Finset.mem_filter.mp hy_mem
    have hxy_nat : x < y := by exact_mod_cast hy_data.2.1
    have hy_min : ∀ q ∈ s, y ≤ q := by
      intro q hq
      exact Finset.min'_le s q hq
    have hy_not : y ∉ s.erase y := by simp
    have hcons : Finset.cons y (s.erase y) hy_not = s := by
      ext q
      simp [hy_mem]
    have hsort : s.sort (· ≤ ·) = y :: (s.erase y).sort (· ≤ ·) := by
      calc
        s.sort (· ≤ ·) = (Finset.cons y (s.erase y) hy_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = y :: (s.erase y).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hy_min q (Finset.mem_of_mem_erase hq)) hy_not
    have hedge : suzukiFiniteNodeAtom S z x y = suzukiFinitePrimeAtom S z x := by
      apply suzukiFiniteNodeAtom_eq_primeAtom S z y x hx hxz hy_data.2.1
      intro q hq hxq hqy
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, lt_trans (by exact_mod_cast hqy) hy_data.2.2⟩
      have hyq : y ≤ q := hy_min q hqs
      exact (not_lt_of_ge (by exact_mod_cast hyq : (y : ℝ) ≤ (q : ℝ))) hqy
    have herase : s.erase y = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (y : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqs : q ∈ s := Finset.mem_of_mem_erase hq
        have hqne : q ≠ y := (Finset.mem_erase.mp hq).1
        have hyq : y < q := lt_of_le_of_ne (hy_min q hqs) (Ne.symm hqne)
        rw [hs] at hqs
        have hqd := Finset.mem_filter.mp hqs
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hyq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hxy : (x : ℝ) < (y : ℝ) := hy_data.2.1
        have hqs : q ∈ s := by
          rw [hs]
          exact Finset.mem_filter.mpr ⟨hqd.1, lt_trans hxy hqd.2.1, hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqy
          subst q
          exact (lt_irrefl (y : ℝ)) hqd.2.1, hqs⟩
    have herase_ssubset : s.erase y ⊂ s := Finset.erase_ssubset hy_mem
    have htail := ih (s.erase y) herase_ssubset y
      hy_data.1 hy_data.2.2 herase
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑y :: (((s.erase y).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z y * g y +
          ∑ q ∈ s.erase y, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hedge, htail']
    congr 1
    rw [add_comm, Finset.sum_erase_add s
      (fun q => suzukiFinitePrimeAtom S z q * g q) hy_mem]
  · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hgap : ∀ q ∈ S.prodPrimes.primeFactors,
        x < q → (q : ℝ) < z → False := by
      intro q hq hxq hqz
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, hqz⟩
      simp [hs_empty] at hqs
    have hedge := suzukiFiniteNodeAtom_eq_primeAtom S z z x hx hxz hxz hgap
    simp [hs_empty, suzukiFiniteNodeAtomSum, hedge]
/-- The real finite-node atom sum, with genuine endpoints `w,z`, is exactly
Suzuki's finite prime sum for `g x = H (log D / log x)`. -/
private theorem suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) (_hwz : w ≤ z) :
    suzukiFiniteNodeAtomSum S z (fun x => H (Real.log D / Real.log x))
        (suzukiFiniteNodes S w z) =
      suzukiLemmaEightSixPrimeSum S D w z H := by
  classical
  let carrier : Finset ℕ := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  change suzukiFiniteNodeAtomSum S z g
      (w :: (carrier.sort (· ≤ ·)).map (fun p : ℕ => (p : ℝ)) ++ [z]) = _
  by_cases hne : carrier.Nonempty
  · let p : ℕ := carrier.min' hne
    have hp_mem : p ∈ carrier := Finset.min'_mem carrier hne
    have hp_data : p ∈ S.prodPrimes.primeFactors ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
      dsimp [carrier] at hp_mem
      exact Finset.mem_filter.mp hp_mem
    have hp_min : ∀ q ∈ carrier, p ≤ q := by
      intro q hq
      exact Finset.min'_le carrier q hq
    have hp_not : p ∉ carrier.erase p := by simp
    have hcons : Finset.cons p (carrier.erase p) hp_not = carrier := by
      ext q
      simp [hp_mem]
    have hsort : carrier.sort (· ≤ ·) = p :: (carrier.erase p).sort (· ≤ ·) := by
      calc
        carrier.sort (· ≤ ·) =
            (Finset.cons p (carrier.erase p) hp_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = p :: (carrier.erase p).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hp_min q (Finset.mem_of_mem_erase hq)) hp_not
    have hfilter :
        S.prodPrimes.primeFactors.filter
            (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z) =
          S.prodPrimes.primeFactors.filter
            (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := by simpa [carrier] using hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
          by exact_mod_cast hp_min q hqc, (Finset.mem_filter.mp hq).2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hqd.1, hp_data.2.1.trans hqd.2.1, hqd.2.2⟩
    have hfirst : suzukiFiniteNodeAtom S z w p = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hfilter]
      ring
    have herase : carrier.erase p = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := Finset.mem_of_mem_erase hq
        have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hpq : p < q := lt_of_le_of_ne (hp_min q hqc) (Ne.symm hqne)
        have hqd : q ∈ S.prodPrimes.primeFactors ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
          simpa [carrier] using hqc
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hpq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hqc : q ∈ carrier := by
          dsimp [carrier]
          exact Finset.mem_filter.mpr ⟨hqd.1,
            hp_data.2.1.trans (le_of_lt hqd.2.1), hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqp
          subst q
          exact (lt_irrefl (p : ℝ)) hqd.2.1, hqc⟩
    have htail := suzukiFiniteNodeAtomSum_tail_eq_primeSum S z g p
      hp_data.1 hp_data.2.2 (carrier.erase p) herase
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hfirst, zero_mul, zero_add]
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑p :: (((carrier.erase p).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z p * g p +
          ∑ q ∈ carrier.erase p, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [htail']
    rw [add_comm, Finset.sum_erase_add carrier
      (fun q => suzukiFinitePrimeAtom S z q * g q) hp_mem]
    unfold suzukiFinitePrimeAtom suzukiLocalRatio
    unfold suzukiLemmaEightSixPrimeSum
    simp [carrier, g, Nat.cast_le, mul_assoc]
  · have hc_empty : carrier = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hw_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      simpa [carrier] using hc_empty
    have hz_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      ext p
      simp
    have hedge : suzukiFiniteNodeAtom S z w z = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hw_filter, hz_filter]
      simp
    simp [hc_empty, carrier, suzukiFiniteNodeAtomSum, hedge, suzukiLemmaEightSixPrimeSum]
end MathlibNt.SieveTheory.SwitchingPrinciple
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
@[simp] private theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]
end ErrorSign
/-- The shared exponential base is positive on every source range below. -/
private lemma errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)
/-- Strict positivity of `q_D^±` on the range used by Lemma 8.7. -/
private theorem qD_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d Δ s : ℝ}
    (hD : 1 < D) (hs : 1 < s) (hT : 0 < H.T sign (s - 1)) :
    0 < qD H sign D d Δ s := by
  unfold qD
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsm0 : 0 < s - 1 := sub_pos.mpr hs
  have hbase : 0 < 1 + s ^ d / Real.log D := errorBase_pos hD hs0.le
  exact mul_pos
    (mul_pos
      (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hsm0 _)) hT)
    (Real.rpow_pos_of_pos (div_pos hs0 hsm0) _)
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
/-- Suzuki Lemma 8.4 at the exact real base cutoff.  The proof uses the
production real-node Abel identity and prime-atom assembly.  Lemma 8.6 is not
needed in the base case: its integral estimate would be weaker than this exact
telescoping identity. -/
private theorem suzukiVOneNormalized_eq_localRatio_sub_one
    (S : BoundingSieve) (D β z : ℝ)
    (hyz : suzukiYOne D β ≤ z) :
    suzukiVOneNormalized S D β z =
      suzukiLocalRatio S (suzukiYOne D β) z - 1 := by
  rw [suzukiVOneNormalized]
  rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    S D (suzukiYOne D β) z (fun _ => 1) hyz]
  rw [suzukiFiniteNodeAbel_atoms]
  have hvar : ∀ nodes : List ℝ,
      LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) (fun _ => 1) nodes = 0 := by
    intro nodes
    induction nodes with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => simp [LinearSieve.finiteNodeVariationSum, ih]
  rw [hvar]
  simp [suzukiLocalRatio]
/-- At κ = 1 and on the base source interval, Suzuki's continuous layer is
`f₁(s) = ((β+1)-s)/s`. -/
private theorem suzukiLayer_one_eq_base_main
    {β s : ℝ} (hs : 0 < s) (hsβ : s ≤ β + 1) :
    suzukiLayer 1 β 1 s = (β + 1 - s) / s := by
  rw [suzukiLayer_one]
  simp only [baseLower, min_eq_left hsβ, dPowDensity]
  norm_num
  field_simp
/-- The one-term source-parity sum is exactly `f₁`. -/
private theorem finiteSourceLayer_one_eq_suzukiLayer (β s : ℝ) :
    finiteSourceLayer 1 β 1 s = suzukiLayer 1 β 1 s := by
  simp [finiteSourceLayer]
/-- Replacing a real lower cutoff by `max(w,2)` does not change the finite
Euler ratio: every member of `prodPrimes.primeFactors` is a prime and hence at
least two.  This is the exact endpoint repair used in Suzuki's base case. -/
private theorem suzukiLocalRatio_eq_max_two
    (S : BoundingSieve) (w z : ℝ) :
    suzukiLocalRatio S w z = suzukiLocalRatio S (max w 2) z := by
  unfold suzukiLocalRatio
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hwp, hpz⟩
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
    exact ⟨hp, max_le hwp hp2, hpz⟩
  · rintro ⟨hp, hwp, hpz⟩
    exact ⟨hp, (le_max_left w 2).trans hwp, hpz⟩
/-- N=1, κ=1 local-product closure.

This is the finite content of Suzuki (14.8), before the paper-specific
`T̂⁺` absorption: the main term is the genuine continuous `f₁(s)`, and the
remaining loss is the explicit dimension-one local-product error
`K(β+1)²/(s log D)`.

The production local-product contract starts at `2`.  As in Suzuki's proof, we
therefore replace `y₁` by `max(y₁,2)`, use the exact carrier equality above,
and then enlarge the elementary logarithmic bound back to `y₁`. -/
private theorem suzukiVOneNormalized_le_fOne_add_localError
    {S : BoundingSieve} {D β z s K : ℝ}
    (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hz : z = D ^ (1 / s))
    (hz2 : 2 ≤ z)
    (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiVOneNormalized S D β z ≤
      finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * Real.log D) := by
  have hβp : 0 < β + 1 := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hy_formula : Real.log (suzukiYOne D β) = Real.log D / (β + 1) := by
    rw [suzukiYOne, Real.log_rpow hD0]
    ring
  have hz_formula : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hExp : 1 / (β + 1) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hs hsβ
  have hyz : suzukiYOne D β ≤ z := by
    rw [suzukiYOne, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le hExp
  let w : ℝ := max (suzukiYOne D β) 2
  have hw2 : 2 ≤ w := le_max_right _ _
  have hwz : w ≤ z := max_le hyz hz2
  have hy1 : 1 < suzukiYOne D β := by
    rw [suzukiYOne]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := hy1.trans_le (le_max_left _ _)
  have hlogy : 0 < Real.log (suzukiYOne D β) := Real.log_pos hy1
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogz : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz2)
  have hyw : suzukiYOne D β ≤ w := le_max_left _ _
  have hlogyw : Real.log (suzukiYOne D β) ≤ Real.log w :=
    Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hy1) (zero_lt_one.trans hw1) hyw
  have hinv : 1 / Real.log w ≤ 1 / Real.log (suzukiYOne D β) :=
    one_div_le_one_div_of_le hlogy hlogyw
  have hquot : Real.log z / Real.log w ≤
      Real.log z / Real.log (suzukiYOne D β) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hlogz.le
  have hKquot : K / Real.log w ≤ K / Real.log (suzukiYOne D β) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hK
  have hprodmono :
      (Real.log z / Real.log w) * (1 + K / Real.log w) ≤
        (Real.log z / Real.log (suzukiYOne D β)) *
          (1 + K / Real.log (suzukiYOne D β)) := by
    exact mul_le_mul hquot (by linarith [hKquot])
      (by positivity) (by positivity)
  rw [suzukiVOneNormalized_eq_localRatio_sub_one S D β z hyz]
  have hprod := hlocal w z hw2 hwz
  have hratioMax : suzukiLocalRatio S w z - 1 ≤
      (Real.log z / Real.log (suzukiYOne D β)) *
        (1 + K / Real.log (suzukiYOne D β)) - 1 :=
    (sub_le_sub_right hprod 1).trans (sub_le_sub_right hprodmono 1)
  have hratio : suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
      (Real.log z / Real.log (suzukiYOne D β)) *
        (1 + K / Real.log (suzukiYOne D β)) - 1 :=
    by simpa [w, suzukiLocalRatio_eq_max_two] using hratioMax
  calc
    suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
        (Real.log z / Real.log (suzukiYOne D β)) *
          (1 + K / Real.log (suzukiYOne D β)) - 1 := hratio
    _ = (β + 1 - s) / s + K * (β + 1) ^ 2 / (s * Real.log D) := by
      rw [hy_formula, hz_formula]
      field_simp
      ring
    _ = finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 /
          (s * Real.log D) := by
      rw [finiteSourceLayer_one_eq_suzukiLayer,
        suzukiLayer_one_eq_base_main hs hsβ]
/-- Unnormalized form of the N=1 base estimate, with the exact source `V(z)`
factor displayed. -/
private theorem suzukiVOne_le_V_mul_fOne_add_localError
    {S : BoundingSieve} {D β z s K : ℝ}
    (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hz : z = D ^ (1 / s)) (hz2 : 2 ≤ z) (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiVOne S D β z ≤ suzukiVProduct S z *
      (finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * Real.log D)) := by
  unfold suzukiVOne
  exact mul_le_mul_of_nonneg_left
    (suzukiVOneNormalized_le_fOne_add_localError
      hD hβ hs hsβ hz hz2 hK hlocal)
    (suzukiVProduct_pos S z).le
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
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
private theorem SwitchingPrinciple.suzukiVProduct_natCeil_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt, hz, Nat.lt_ceil]
private theorem cube_carrier_bridge (Dnat p : ℕ) :
    Dnat ≤ p ^ 3 ↔ (Dnat : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
  have hcast : (Dnat : ℝ) ≤ (p : ℝ) ^ 3 ↔ Dnat ≤ p ^ 3 := by
    norm_cast
  have hr := Real.rpow_inv_le_iff_of_pos
    (x := (Dnat : ℝ)) (y := (p : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr ⊢
  exact hcast.symm.trans hr.symm
@[simp] private theorem suzukiYOne_two (D : ℝ) :
    suzukiYOne D 2 = D ^ (1 / 3 : ℝ) := by
  norm_num [suzukiYOne]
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
open scoped Classical BigOperators Interval
open MeasureTheory Set Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
/-- For every odd source layer of index at least three, the weighted layer
`s f_n(s)` is constant on Suzuki's short initial interval. -/
private theorem odd_layer_weighted_eq_at_beta_add_one
    {β s : ℝ} {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hs : 0 < s) (hsβ : s ≤ β + 1) :
    s * suzukiLayer 1 β n s =
      (β + 1) * suzukiLayer 1 β n (β + 1) := by
  obtain ⟨k, hk⟩ := hn
  have hkpos : 0 < k := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  subst k
  subst n
  let m : ℕ := 2 * j + 1
  have hnform : 2 * (j + 1) + 1 = m + 2 := by dsimp [m]; omega
  rw [hnform]
  have hbpos : 0 < β + 1 := hs.trans_le hsβ
  have hlower_s : recursionLower β s (m + 2) = β + 1 := by
    unfold recursionLower sourceEpsilon
    have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
    rw [hmod]
    norm_num only [Nat.cast_one]
    rw [max_eq_right hsβ]
    apply min_eq_left
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  have hlower_b : recursionLower β (β + 1) (m + 2) = β + 1 := by
    unfold recursionLower sourceEpsilon
    have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
    rw [hmod]
    norm_num only [Nat.cast_one, max_self]
    apply min_eq_left
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  calc
    s * suzukiLayer 1 β (m + 2) s =
        s ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) s := by norm_num
    _ = suzukiLayerNumerator 1 β (m + 2) s :=
      rpow_mul_suzukiLayer 1 β (m + 2) hs
    _ = suzukiLayerNumerator 1 β (m + 2) (β + 1) := by
      rw [suzukiLayerNumerator_succ_succ, suzukiLayerNumerator_succ_succ,
        hlower_s, hlower_b]
    _ = (β + 1) ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) (β + 1) :=
      (rpow_mul_suzukiLayer 1 β (m + 2) hbpos).symm
    _ = (β + 1) * suzukiLayer 1 β (m + 2) (β + 1) := by norm_num
/-- Exact κ=1 continuous identity used in Suzuki Case II:
`((β+1)/s) T_N(β+1) + T_1(s) = T_N(s)` for odd `N`. -/
private theorem finiteSourceLayer_caseII_identity
    {β s : ℝ} {N : ℕ} (hN : Odd N)
    (hs : 0 < s) (hsβ : s ≤ β + 1) :
    ((β + 1) / s) * finiteSourceLayer 1 β N (β + 1) +
        finiteSourceLayer 1 β 1 s = finiteSourceLayer 1 β N s := by
  classical
  have hN1 : 1 ≤ N := by rcases hN with ⟨k, rfl⟩; omega
  have hpar : N % 2 = 1 := Nat.odd_iff.mp hN
  have hrepr (x : ℝ) : finiteSourceLayer 1 β N x =
      ∑ n ∈ sourceParityIndices N, suzukiLayer 1 β n x := by
    unfold finiteSourceLayer sourceParityIndices
    rw [hpar]
    simp only [Finset.sum_filter]
  have hone_mem : 1 ∈ sourceParityIndices N := by
    simp [sourceParityIndices, hN1, hpar]
  rw [hrepr, hrepr, finiteSourceLayer_one_eq_suzukiLayer]
  have hsplit_s := Finset.sum_erase_add (sourceParityIndices N)
    (fun n => suzukiLayer 1 β n s) hone_mem
  have hsplit_b := Finset.sum_erase_add (sourceParityIndices N)
    (fun n => suzukiLayer 1 β n (β + 1)) hone_mem
  rw [← hsplit_s, ← hsplit_b]
  have hbase_b : suzukiLayer 1 β 1 (β + 1) = 0 := by
    apply suzukiLayer_eq_zero_of_le 1 β 1
    norm_num
  rw [hbase_b, add_zero]
  have hsum : s * (∑ x ∈ (sourceParityIndices N).erase 1, suzukiLayer 1 β x s) =
      (β + 1) * (∑ x ∈ (sourceParityIndices N).erase 1,
        suzukiLayer 1 β x (β + 1)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnmem
    have hnidx := Finset.mem_of_mem_erase hnmem
    have hnrange : 1 ≤ n ∧ n ≤ N := by
      exact Finset.mem_Icc.mp (Finset.mem_filter.mp hnidx).1
    have hnpar : n % 2 = 1 := (Finset.mem_filter.mp hnidx).2.trans hpar
    have hnodd : Odd n := Nat.odd_iff.mpr hnpar
    have hnneq : n ≠ 1 := (Finset.mem_erase.mp hnmem).1
    exact odd_layer_weighted_eq_at_beta_add_one hnodd (by omega) hs hsβ
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp [hsne]
  nlinarith
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
/-- The standard natural encoding of Suzuki's real cutoff `D^(1/3)` implies
its exact strict membership rule.  Thus `y` is the ceiling cube root: the last
integer below the real cutoff is `y-1`. -/
private theorem suzukiSourceCubeCut_of_ceilingCube
    (S : BoundingSieve) {D y z : ℕ}
    (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    SuzukiSourceCubeCut S D y z := by
  intro p _
  constructor
  · intro hpy
    have hp : p ≤ y - 1 := by omega
    have hpow : p ^ 3 ≤ (y - 1) ^ 3 := Nat.pow_le_pow_left hp 3
    omega
  · intro hpD
    by_contra hpy
    have hyp : y ≤ p := Nat.le_of_not_gt hpy
    have hpow : y ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hyp 3
    omega
/-- The source base layer vanishes below the cubic cutoff. -/
private theorem suzukiSourceV_one_eq_zero_of_cubeCut
    (S : BoundingSieve) {D y z : ℕ} (hyz : y ≤ z)
    (hcut : SuzukiSourceCubeCut S D y z) :
    suzukiSourceV S 1 D y = 0 := by
  classical
  rw [suzukiSourceV_one]
  apply sum_eq_zero
  intro p hp
  have hp' := mem_filter.mp hp
  have hpy : p ∈ suzukiSupportedBelow S y := hp'.1
  have hpz : p ∈ suzukiSupportedBelow S z := by
    simp only [suzukiSupportedBelow, mem_filter] at hpy ⊢
    exact ⟨hpy.1, hpy.2.trans_le hyz⟩
  have hp3 : p ^ 3 < D := (hcut p hpz).mp ((mem_filter.mp hpy).2)
  exact False.elim ((Nat.not_lt_of_ge hp'.2) hp3)
/-- Every odd source layer of index at least three is unchanged when its outer
cutoff is enlarged from the cubic cutoff `y` to `z`.  This is immediate from
Suzuki's literal odd-index carrier `p^3 < D`; no global hypothesis `z^n ≤ D`
is involved. -/
private theorem suzukiSourceV_eq_of_cubeCut_of_odd
    (S : BoundingSieve) {n D y z : ℕ} (hn2 : 2 ≤ n) (hn : Odd n)
    (hyz : y ≤ z) (hcut : SuzukiSourceCubeCut S D y z) :
    suzukiSourceV S n D z = suzukiSourceV S n D y := by
  classical
  have hpred : 0 < n - 1 := by omega
  have hnrepr : n - 1 + 1 = n := by omega
  rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred,
    suzukiSourceV_succ_of_pos S hpred]
  apply sum_congr
  · ext p
    simp only [suzukiSourceOuterCarrier, mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpzlt⟩, hlower, hupper⟩
      have hpz : p ∈ suzukiSupportedBelow S z := by
        exact mem_filter.mpr ⟨hpP, hpzlt⟩
      have hp3 : p ^ 3 < D := hupper (by simpa [hnrepr] using hn)
      exact ⟨⟨hpP, (hcut p hpz).mpr hp3⟩, hlower, hupper⟩
    · rintro ⟨⟨hpP, hpylt⟩, hlower, hupper⟩
      exact ⟨⟨hpP, hpylt.trans_le hyz⟩, hlower, hupper⟩
  · intro p hp
    rfl
/-- Source-faithful Case-II cutoff identity (Suzuki (14.24), at `β = 2`).

The selected indices are odd.  The `n=1` layer vanishes at the natural cubic
cutoff, while every selected `n≥3` layer has Suzuki's own outer carrier
`p^3<D`, hence is already supported below `y`.  In particular this proof does
not pass through `section14ExtendedV` and does not assume the false-for-`N>3`
global bridge `z^N ≤ D`. -/
private theorem suzukiSourceParitySum_caseII_cut
    (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
    (hcut : SuzukiSourceCubeCut S D y z) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z := by
  classical
  have hN1 : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
  have hone : 1 ∈ sourceParityIndices N := by
    simp [sourceParityIndices, hN1, hNmod]
  have hbase : suzukiSourceV S 1 D y = 0 :=
    suzukiSourceV_one_eq_zero_of_cubeCut S hyz hcut
  rw [← Finset.sum_erase_add _ _ hone, ← Finset.sum_erase_add _ _ hone]
  rw [hbase, add_zero]
  have htail :
      (∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D z) =
        ∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D y := by
    apply sum_congr rfl
    intro n hnmem
    have hnsel : n ∈ sourceParityIndices N := mem_of_mem_erase hnmem
    have hn1 : n ≠ 1 := ne_of_mem_erase hnmem
    have hnbounds : 1 ≤ n ∧ n ≤ N := by
      exact mem_Icc.mp (mem_filter.mp hnsel).1
    have hnodd : Odd n := by
      rw [Nat.odd_iff]
      exact (mem_filter.mp hnsel).2.trans hNmod
    exact suzukiSourceV_eq_of_cubeCut_of_odd S (by omega) hnodd hyz hcut
  rw [htail]
/-- (14.24) with the natural hypotheses expressing `y = D^(1/3)` for strict
integer prime cutoffs. -/
private theorem suzukiSourceParitySum_caseII_cut_of_ceilingCube
    (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
    (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z :=
  suzukiSourceParitySum_caseII_cut S hN hyz
    (suzukiSourceCubeCut_of_ceilingCube S hyLower hyUpper)
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- The source-faithful base layer is exactly Suzuki's finite `V₁` object at
`β = 2`.  This identification uses the literal source carrier `D ≤ p³` and no
legacy extended-layer object. -/
private theorem suzukiSourceV_one_eq_suzukiVOne_two
    (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 (z : ℝ) := by
  classical
  rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne_two,
    suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
  apply Finset.sum_congr
  · ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpz⟩, hp3⟩
      exact ⟨hpP, (cube_carrier_bridge D p).mp hp3, by exact_mod_cast hpz⟩
    · rintro ⟨hpP, hrootp, hpz⟩
      exact ⟨⟨hpP, by exact_mod_cast hpz⟩,
        (cube_carrier_bridge D p).mpr hrootp⟩
  · intro p hp
    have hpz : (p : ℝ) < (z : ℝ) := (Finset.mem_filter.mp hp).2.2
    simp only [mul_one]
    symm
    have hratio :
        (∏ q ∈ S.prodPrimes.primeFactors.filter
            (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
          (1 - S.nu q)⁻¹) = suzukiLocalRatio S (p : ℝ) (z : ℝ) := by
      unfold suzukiLocalRatio
      congr 2
      ext q
      simp
    rw [hratio]
    calc
      suzukiVProduct S (z : ℝ) *
          (S.nu p * suzukiLocalRatio S (p : ℝ) (z : ℝ)) =
          S.nu p * (suzukiVProduct S (z : ℝ) *
            suzukiLocalRatio S (p : ℝ) (z : ℝ)) := by ring
      _ = S.nu p * sourceDiscreteEuler S p := by
        rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]
/-- Pure source-native finite Case-II assembly.  The exact ceiling-cube
hypotheses produce Suzuki's cutoff identity internally; the two analytic inputs
are already stated on the source parity sum and source `V₁`. -/
private theorem caseII_source_finite_assembly
    {S : BoundingSieve} {β s K Vz endpointErr : ℝ} {N D y z : ℕ}
    (hN : Odd N) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr)
    (hbase : suzukiSourceV S 1 D z ≤
      Vz * (finiteSourceLayer 1 β 1 s +
        K * (β + 1) ^ 2 / (s * Real.log (D : ℝ)))) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      Vz * finiteSourceLayer 1 β N s + endpointErr +
        Vz * (K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
  rw [suzukiSourceParitySum_caseII_cut_of_ceilingCube S hN hyz hyLower hyUpper]
  calc
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z ≤
      Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr +
        Vz * (finiteSourceLayer 1 β 1 s +
          K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) :=
      add_le_add hendpoint hbase
    _ = Vz * finiteSourceLayer 1 β N s + endpointErr +
          Vz * (K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
      rw [← finiteSourceLayer_caseII_identity hN hs hsβ]
      ring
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
set_option maxHeartbeats 800000
/-- At odd depth, the endpoint value of the finite source layer is
nonnegative on its exact parity domain. -/
private theorem caseII_finiteSourceLayer_three_nonneg {N : ℕ} (hN : Odd N) :
    0 ≤ finiteSourceLayer 1 2 N 3 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) N
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
  simp [KappaOneModel.parityDomain, hmod]
  norm_num
/-- The explicit `Σ₁₁` endpoint loss is nonnegative in the Case-II range. -/
private theorem caseIIEndpointSigma11_nonneg {N D : ℕ} {K σ : ℝ}
    (hN : Odd N) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) :
    0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ := by
  have hFprev : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
    have hprev : (N - 1) % 2 = 0 := by omega
    simp [KappaOneModel.parityDomain, hprev]
  have hlogw : 0 < Real.log ((D : ℝ) ^ (1 / σ)) :=
    Real.log_pos (by linarith)
  unfold caseIIEndpointSigma11
  positivity
/-- The transported `q_D` endpoint contribution is nonnegative under the
Section-13 positivity contract and the Case-II endpoint hypotheses. -/
private theorem caseIIEndpointQD_nonneg
    {H : Section13HatLayers} {N D : ℕ} {d Δ σ C K : ℝ}
    (hH : Section13HatContract H 2) (hD : 1 < (D : ℝ))
    (h3σ : 3 ≤ σ) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) (hC : 0 ≤ C) :
    0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
  have hqnonneg : ∀ t ∈ Set.Icc (3 : ℝ) σ,
      0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t := by
    intro t ht
    rcases ht with ⟨ht3, _htσ⟩
    exact (qD_pos H (ErrorSign.ofDepth N).opposite hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N).opposite (t - 1) (by linarith))).le
  have hint : 0 ≤ ∫ t in (3 : ℝ)..σ,
      qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t :=
    intervalIntegral.integral_nonneg h3σ hqnonneg
  have hq3 : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 :=
    (qD_pos H (ErrorSign.ofDepth N).opposite hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth N).opposite (3 - 1) (by norm_num))).le
  have hlogw : 0 < Real.log ((D : ℝ) ^ (1 / σ)) :=
    Real.log_pos (by linarith)
  unfold caseIIEndpointQD
  positivity
/-- The Case-II logarithmic ratio follows from the two exact power coordinates. -/
private theorem caseII_log_ratio_of_power_identities
    {D y z s : ℝ} (hD : Real.exp 1 ≤ D) (hs : 0 < s)
    (hy : y = D ^ (1 / 3 : ℝ)) (hz : z = D ^ (1 / s)) :
    Real.log z / Real.log y = 3 / s := by
  have hDpos : 0 < D := (Real.exp_pos 1).trans_le hD
  have hDgt1 : 1 < D := by
    have hexp : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hexp.trans_le hD
  have hlogD : 0 < Real.log D := Real.log_pos hDgt1
  have hlogy : Real.log y = (1 / 3 : ℝ) * Real.log D := by
    rw [hy, Real.log_rpow hDpos]
  have hlogz : Real.log z = (1 / s) * Real.log D := by
    rw [hz, Real.log_rpow hDpos]
  rw [hlogz, hlogy]
  field_simp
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
/-- Suzuki's finite Euler product is unchanged when a strict real cutoff is
replaced by its natural ceiling. -/
private theorem suzukiVProduct_natCeil_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  exact SwitchingPrinciple.suzukiVProduct_natCeil_eq S hz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- At the cubic endpoint the opposite-sign `q_D` is completely explicit from
Section 13 initial data. -/
private theorem qD_minus_three_eq
    {H : Section13HatLayers} {D d Δ : ℝ}
    (hH : Section13HatContract H 2) :
    qD H .minus D d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
  have hinit := hH.initial_minus 2 (by norm_num) (by norm_num)
  simp only [qD, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  have hT : H.T .minus 2 = 1 / 2 := by
    rw [weightedHat] at hinit
    norm_num [Real.rpow_two] at hinit ⊢
    linarith
  rw [hT]
  have hc : (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * 2 * (1 / 2) =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) := by ring
  exact Or.inl hc
/-- In odd Case II, the endpoint `q_D` in the transported Case-I remainder is
the explicit minus-sign cubic value. -/
private theorem qD_opposite_three_eq_of_odd
    {H : Section13HatLayers} {N : ℕ} {D d Δ : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N) :
    qD H (ErrorSign.ofDepth N).opposite D d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
  rw [ErrorSign.ofDepth_of_odd hN]
  exact qD_minus_three_eq hH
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
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- At the exact source point `y = D^(1/3)`, the integral contribution pays
both the cubic lambda comparison and the product-ratio excess. -/
private theorem caseIIPositiveDeltaIntegralPart_source_exact_relative
    (H : Section13HatLayers) {N : ℕ} {D d Δ σ C K s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hiii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite D d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) D d 0 3)
    (hcubic : lambda H (ErrorSign.ofDepth N) D d 0 3 ≤
      perturbation D d 0 3 *
        lambda H (ErrorSign.ofDepth N) D d 0 s) :
    caseIIPositiveDeltaIntegralPart H N D (D ^ (1 / (3 : ℝ)))
        d Δ σ C K s ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
        (Real.log D) ^ (-Δ) *
        ((1 + 3 * K / Real.log D) *
          (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3) := by
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  let R : ℝ := perturbation D d 0 3
  let E : ℝ := errorEnvelope H N D d s
  let L : ℝ := (Real.log D) ^ (-Δ)
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let I : ℝ := ∫ t in (3 : ℝ)..σ,
    qD H (ErrorSign.ofDepth N).opposite D d Δ t
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hlogy : Real.log (D ^ (1 / (3 : ℝ))) = (1 / 3 : ℝ) * Real.log D := by
    rw [Real.log_rpow (zero_lt_one.trans hD)]
  have hratio : 1 + K / Real.log (D ^ (1 / (3 : ℝ))) =
      1 + 3 * K / Real.log D := by
    rw [hlogy]
    field_simp [ne_of_gt hlog]

  have hlambda : lambda H (ErrorSign.ofDepth N) D d 0 s = s * E := by
    dsimp [E]
    unfold lambda errorEnvelope
    norm_num [Real.rpow_add hs]
    ring
  have hI : (1 / s) * I ≤ (c * R) * E := by
    have hchain : I ≤ c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s) := by
      calc
        I ≤ c * lambda H (ErrorSign.ofDepth N) D d 0 3 := by
          simpa [I, c] using hiii
        _ ≤ c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s) :=
          mul_le_mul_of_nonneg_left (by simpa [R] using hcubic)
            (by simpa [c] using hcut)
    have hscaled := mul_le_mul_of_nonneg_left hchain (one_div_nonneg.mpr hs.le)
    calc
      (1 / s) * I ≤ (1 / s) *
          (c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s)) := hscaled
      _ = (c * R) * E := by
        rw [hlambda]
        field_simp [ne_of_gt hs]

  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hL : 0 ≤ L := by dsimp [L]; exact Real.rpow_nonneg hlog.le _
  have hr : 0 ≤ 1 + 3 * K / Real.log D := by positivity
  have hscale : 0 ≤ (1 + 3 * K / Real.log D) * P * L := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hI hscale
  rw [caseIIPositiveDeltaIntegralPart, hratio]
  change (3 / s) * (1 + 3 * K / Real.log D) *
      (P * L * ((1 / 3) * I)) ≤
    P * E * L * ((1 + 3 * K / Real.log D) * c * R)
  calc
    _ = ((1 + 3 * K / Real.log D) * P * L) * ((1 / s) * I) := by ring
    _ ≤ ((1 + 3 * K / Real.log D) * P * L) * ((c * R) * E) := hscaled
    _ = _ := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- Euler products are literally unchanged by replacing a strict real cutoff
with its natural ceiling. -/
private theorem suzukiVProduct_natCeil_real_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  exact suzukiVProduct_natCeil_eq S hz
/-- The rounded integral term is bounded at the genuine real cubic coordinate.
No equality between the cube root and the cast of its ceiling is needed. -/
private theorem caseIIRoundedIntegralPart_source_relative
    (H : Section13HatLayers) {N : ℕ} {D yr d Δ σ C K s : ℝ}
    (hyr : yr = D ^ (1 / (3 : ℝ)))
    (hD : 1 < D) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hiii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite D d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) D d 0 3)
    (hcubic : lambda H (ErrorSign.ofDepth N) D d 0 3 ≤
      perturbation D d 0 3 *
        lambda H (ErrorSign.ofDepth N) D d 0 s) :
    caseIIPositiveDeltaIntegralPart H N D yr d Δ σ C K s ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
        (Real.log D) ^ (-Δ) *
        ((1 + 3 * K / Real.log D) *
          (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3) := by
  rw [hyr]
  exact caseIIPositiveDeltaIntegralPart_source_exact_relative
    H hD hs hC hK hcut hiii hcubic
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
/-- Sharp source-native Case-II assembly when the target cutoff is the natural
ceiling of the exact real power coordinate. -/
private theorem caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
    (S : BoundingSieve)
    {K s endpointErr : ℝ} {N D y z : ℕ}
    (hN : Odd N)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hs : 0 < s) (hs3 : s ≤ 3) (hK : 0 ≤ K)
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
          ((3 / s) * finiteSourceLayer 1 2 N 3) + endpointErr) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s + endpointErr +
        suzukiVProduct S (z : ℝ) * (9 * K / (s * Real.log (D : ℝ))) := by
  have hDone : 1 < (D : ℝ) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hVz : suzukiVProduct S (z : ℝ) =
      suzukiVProduct S ((D : ℝ) ^ (1 / s)) :=
    suzukiVProduct_natCeil_eq S hzceil
  have hDnat : 0 < D := by omega
  have hzr0 : 0 < (D : ℝ) ^ (1 / s) :=
    natCast_rpow_one_div_pos hDnat s
  have hVOneRound :
      suzukiVOne S (D : ℝ) 2 (z : ℝ) =
        suzukiVOne S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) := by
    have hNorm :
        suzukiVOneNormalized S (D : ℝ) 2 (z : ℝ) =
          suzukiVOneNormalized S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) := by
      unfold suzukiVOneNormalized suzukiLemmaEightSixPrimeSum
      apply Finset.sum_congr
      · ext p
        simp only [mem_filter]
        rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hzr0 hzceil]
      · intro p hp
        have hsuffix :
            (∏ q ∈ S.prodPrimes.primeFactors.filter
                (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
              (1 - S.nu q)⁻¹) =
              ∏ q ∈ S.prodPrimes.primeFactors.filter
                (fun q : ℕ => p ≤ q ∧
                  (q : ℝ) < (D : ℝ) ^ (1 / s)),
                (1 - S.nu q)⁻¹ := by
          congr 1
          ext q
          simp only [mem_filter]
          rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hzr0 hzceil]
        rw [hsuffix]
    unfold suzukiVOne
    rw [suzukiVProduct_natCeil_eq S hzceil, hNorm]
  have hbase0 : suzukiSourceV S 1 D z ≤
      suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
        (finiteSourceLayer 1 2 1 s +
          K * 3 ^ 2 / (s * Real.log (D : ℝ))) := by
    rw [suzukiSourceV_one_eq_suzukiVOne_two, hVOneRound]
    convert suzukiVOne_le_V_mul_fOne_add_localError
      (S := S) (D := (D : ℝ)) (β := (2 : ℝ))
      (z := (D : ℝ) ^ (1 / s)) (s := s) (K := K)
      hDone (by norm_num) hs (by norm_num at hs3 ⊢; exact hs3)
      rfl hzr2 hK hlocal using 1; ring
  have hbase : suzukiSourceV S 1 D z ≤
      suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
    rw [hVz]
    convert hbase0 using 1; ring
  have hendpoint' :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S (z : ℝ) *
          (((2 : ℝ) + 1) / s * finiteSourceLayer 1 2 N ((2 : ℝ) + 1)) +
          endpointErr := by
    rw [hVz]
    convert hendpoint using 1; norm_num
  have hbase' : suzukiSourceV S 1 D z ≤
      suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s +
          K * ((2 : ℝ) + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
    convert hbase using 1; ring
  have hraw := caseII_source_finite_assembly
    (S := S) (β := (2 : ℝ)) (s := s) (K := K)
    (Vz := suzukiVProduct S (z : ℝ)) (endpointErr := endpointErr)
    hN hs (by norm_num at hs3 ⊢; exact hs3)
    hyz hyLower hyUpper hendpoint' hbase'
  convert hraw using 1; ring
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
/-- Exact-ratio, scale-free rounded transport packet for the source-large branch. -/
private theorem caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D z : ℕ} {yr zr d Δ σ C K B0 s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 3 ≤ σ) (hs1 : 1 < s)
    (hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hsmall : (3 : ℝ) ^ d ≤ Real.log (D : ℝ))
    (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
    (hP : 3 ≤ C * Real.exp (Real.sqrt K))
    (hyr : yr = (D : ℝ) ^ (1 / (3 : ℝ)))
    (_hzr : zr = (D : ℝ) ^ (1 / s))
    (hz : z = ⌈zr⌉₊) :
    caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
        suzukiVProduct S (z : ℝ) *
          (K * 3 ^ 2 / (s * Real.log (D : ℝ))) ≤
      B0 + suzukiVProduct S (z : ℝ) *
        (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
          (C * Real.exp (Real.sqrt K)) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by
  have hD1 : 1 < (D : ℝ) := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD
  have hD0 : 0 < (D : ℝ) := zero_lt_one.trans hD1
  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1) hD0 hD
  have hlog : 0 < Real.log (D : ℝ) := zero_lt_one.trans_le hlog1
  have hs : 0 < s := zero_lt_one.trans hs1
  have hσ0 : 0 < σ := by linarith
  have hF : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
  have hNm : (N - 1) % 2 = 0 := by
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
  have hFp : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hlogyr : Real.log yr = (1 / 3 : ℝ) * Real.log (D : ℝ) := by
    rw [hyr, Real.log_rpow hD0]
  have hlogw : Real.log ((D : ℝ) ^ (1 / σ)) = (1 / σ) * Real.log (D : ℝ) := by
    rw [Real.log_rpow hD0]
  have hratio : 1 + K / Real.log yr = 1 + 3 * K / Real.log (D : ℝ) := by
    rw [hlogyr]; field_simp [ne_of_gt hlog]
  have hthree : 3 / s ≤ (3 : ℝ) := by
    simpa using div_le_self (by norm_num : (0 : ℝ) ≤ 3) hs1.le
  have hSigma : caseIIEndpointSigma11 K N (D : ℝ) σ =
      6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / Real.log (D : ℝ) := by
    unfold caseIIEndpointSigma11; rw [hlogw]; field_simp [ne_of_gt hσ0, ne_of_gt hlog]
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let E : ℝ := errorEnvelope H N (D : ℝ) d s
  have hP0 : 0 ≤ P := by positivity
  have hE0 : 0 ≤ E := by linarith
  have hPE : 1 ≤ P * E := by
    have hP3 : 3 ≤ P := by simpa [P] using hP
    calc 1 = 3 * (1 / 3 : ℝ) := by norm_num
      _ ≤ P * E := mul_le_mul hP3 hE (by norm_num) hP0
  have hmain :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 ≤
        P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := by
    rw [hlogyr]
    have hbase : 0 ≤ 9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (K / ((1 / 3 : ℝ) * Real.log (D : ℝ))) * finiteSourceLayer 1 2 N 3 =
          (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) / s := by ring
      _ ≤ 9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ) := div_le_self hbase hs1.le
      _ = 1 * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := by ring
      _ ≤ P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
  have h11 :
      (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ ≤
        P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := by
    rw [hratio, hSigma]
    let X : ℝ := 6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / Real.log (D : ℝ)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hratio_pos : 0 ≤ 1 + 3 * K / Real.log (D : ℝ) := by positivity
    have hbase : 0 ≤ σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) * X ≤ 3 * (1 + 3 * K / Real.log (D : ℝ)) * X := by gcongr
      _ = σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ) := by dsimp [X]; ring
      _ = 1 * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := by ring
      _ ≤ P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
  have hq3eq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log (D : ℝ)) ^ 2 * ((3 : ℝ) / 2) ^ Δ := qD_opposite_three_eq_of_odd hH hN
  have hx0 : 0 ≤ (3 : ℝ) ^ d / Real.log (D : ℝ) := by positivity
  have hx1 : (3 : ℝ) ^ d / Real.log (D : ℝ) ≤ 1 := (div_le_one hlog).2 hsmall
  have hq3 : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 ≤ 4 * ((3 : ℝ) / 2) ^ Δ := by
    rw [hq3eq]
    have hp : 0 ≤ ((3 : ℝ) / 2) ^ Δ := Real.rpow_nonneg (by norm_num) _
    apply mul_le_mul_of_nonneg_right _ hp
    nlinarith [sq_nonneg ((3 : ℝ) ^ d / Real.log (D : ℝ))]
  have hq3nonneg : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by rw [hq3eq]; positivity
  have hqend :
      (3 / s) * (1 + K / Real.log yr) *
          (P * (Real.log (D : ℝ)) ^ (-Δ) *
            (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
                Real.log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) ≤
        P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) := by
    rw [hratio, hlogw]
    unfold caseIIQDRelativeEndpointCoeffSourceLarge
    let X : ℝ := P * (Real.log (D : ℝ)) ^ (-Δ)
    have hX : 0 ≤ X := by dsimp [X, P]; positivity
    have htail : 0 ≤ 6 * K ^ 2 * σ / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) *
          (X * (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
              ((1 / σ) * Real.log (D : ℝ)) * (3 / 3))) =
          (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) * X *
            (6 * K ^ 2 * σ / Real.log (D : ℝ)) * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by field_simp [ne_of_gt hσ0, ne_of_gt hlog]
      _ ≤ 3 * (1 + 3 * K / Real.log (D : ℝ)) * X *
            (6 * K ^ 2 * σ / Real.log (D : ℝ)) * (4 * ((3 : ℝ) / 2) ^ Δ) := by gcongr
      _ = (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * P * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by dsimp [X]; ring
      _ = P * 1 * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by ring
      _ ≤ P * (3 * E) * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by
        have hbase2 : 0 ≤ P * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by positivity
        have h13 : (1 : ℝ) ≤ 3 * E := by
          calc (1 : ℝ) = 3 * (1 / 3 : ℝ) := by norm_num
            _ ≤ 3 * E := mul_le_mul_of_nonneg_left hE (by norm_num)
        nlinarith
      _ = P * E * ((σ * (216 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) := by ring
  have hlog_cancel :
      (Real.log (D : ℝ)) ^ (Δ - 1) * (Real.log (D : ℝ)) ^ (-Δ) =
        (Real.log (D : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlog]
    congr 1
    ring
  have hbracket :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
          (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K ≤
      caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
          P * E * (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
    have hqsplit :
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K =
          caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
            (3 / s) * (1 + K / Real.log yr) *
              (P * (Real.log (D : ℝ)) ^ (-Δ) *
                (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
                    Real.log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) := by
      unfold caseIIEndpointQD caseIIPositiveDeltaIntegralPart P
      ring
    rw [hqsplit]
    have ht :
        P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) +
        P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) +
        P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) =
        P * E * (Real.log (D : ℝ)) ^ (-Δ) * caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
        P * E * (Real.log (D : ℝ)) ^ (-Δ) * (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
      unfold caseIIEndpointRelativeCoeffSourceLarge caseIIAlgebraicEndpointCoeffSourceLarge
      simp only [div_eq_mul_inv]
      rw [← hlog_cancel]
      ring
    linarith [hmain, h11, hqend, ht]
  have hsource :
      K * 3 ^ 2 / (s * Real.log (D : ℝ)) ≤
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
    have hbase : 0 ≤ 9 * K / Real.log (D : ℝ) := by positivity
    calc
      K * 3 ^ 2 / (s * Real.log (D : ℝ)) =
          (9 * K / Real.log (D : ℝ)) / s := by ring
      _ ≤ 9 * K / Real.log (D : ℝ) := div_le_self hbase hs1.le
      _ ≤ P * E * (9 * K / Real.log (D : ℝ)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hPE hbase
      _ ≤ P * E * (27 * K / Real.log (D : ℝ)) := by
        have hPE0 : 0 ≤ P * E := hPE.trans' zero_le_one
        apply mul_le_mul_of_nonneg_left _ hPE0
        have : 9 * K / Real.log (D : ℝ) ≤ 27 * K / Real.log (D : ℝ) := by
          apply (div_le_div_iff_of_pos_right hlog).2
          nlinarith
        exact this
      _ = P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
        calc
          P * E * (27 * K / Real.log (D : ℝ)) =
              P * E * (27 * K) * (Real.log (D : ℝ))⁻¹ := by
                simp only [div_eq_mul_inv]
                ring
          _ = P * E * (27 * K) *
              ((Real.log (D : ℝ)) ^ (Δ - 1) *
                (Real.log (D : ℝ)) ^ (-Δ)) := by rw [hlog_cancel]
          _ = P * E * (Real.log (D : ℝ)) ^ (-Δ) *
              (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by ring
  have hbracket_source :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
          (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K +
        K * 3 ^ 2 / (s * Real.log (D : ℝ)) ≤
      caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K := by
    linarith
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr :=
    suzukiVProduct_natCeil_real_eq S hz
  unfold caseIIRoundedTransportErr
  rw [hVz]
  dsimp [P, E] at hbracket_source ⊢
  simpa only [mul_add, add_assoc, add_left_comm, add_comm] using add_le_add_left
    (mul_le_mul_of_nonneg_left hbracket_source (suzukiVProduct_pos S zr).le) B0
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
/-- Double-rounded sharp Case-II endpoint transport.

The natural cutoffs are `y = ceil(D^(1/3))` and `z = ceil(D^(1/s))`.
Dimension-one transport and the logarithmic ratio are carried out only at the
exact real roots.  The two Euler products are then returned exactly to their
natural-ceiling cutoffs; no equality between a cast natural cutoff and a real
root is assumed. -/
private theorem caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y z : ℕ} {σ C C1 K ΘK Δ d B0 s : ℝ}
    (hH : Section13HatContract H 2)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
    (hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (h3σ : 3 ≤ σ)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hy2 : 2 ≤ (y : ℝ))
    (hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3)
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ 3)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ0 : 0 ≤ Δ)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)))
    (hs : 0 < s) (hs3 : s ≤ 3)
    (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
        caseIIRoundedTransportErr S H N (D : ℝ)
          ((D : ℝ) ^ (1 / (3 : ℝ))) ((D : ℝ) ^ (1 / s))
          d Δ σ C K B0 s +
        suzukiVProduct S (z : ℝ) * (9 * K / (s * Real.log (D : ℝ))) := by
  let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let zr : ℝ := (D : ℝ) ^ (1 / s)
  have hDone : 1 < (D : ℝ) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hF : 0 ≤ finiteSourceLayer 1 2 N 3 :=
    caseII_finiteSourceLayer_three_nonneg hN
  have hSigma11 : 0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ :=
    caseIIEndpointSigma11_nonneg hN hw2
  have hQD : 0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K :=
    caseIIEndpointQD_nonneg hH hDone h3σ hw2 hC
  have hcaseIRaw :=
    caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y)
      (β := (2 : ℝ)) (σ := σ) (C := C) (C1 := C1) (K := K)
      (ΘK := ΘK) (Δ := Δ) (d := d) (B0 := B0)
      hH hN hN2 hycube (by convert hyceil using 1; norm_num) hyDhalf
      (by norm_num at h3σ ⊢; exact h3σ) hDone
      (by norm_num at hDlarge ⊢; exact hDlarge)
      (by convert hwy using 1; norm_num) hy2
      (by convert hyr2 using 1; norm_num) hw2 hEndpoint
      (by norm_num at hnu ⊢; exact hnu) hC
      (by norm_num at hlog ⊢; exact hlog)
      (by norm_num at hSourceDomain ⊢; exact hSourceDomain)
      (by norm_num at hErrorTransport ⊢; exact hErrorTransport)
      (by norm_num at hIH ⊢; exact hIH)
      (by norm_num at hErrorThreshold ⊢; exact hErrorThreshold) hK hlocal
      hClaim14_6_ii hΔ0
      (by convert hCeilFull using 1; norm_num)
      (by convert hT using 1; norm_num)
      (by convert hClaim14_13 using 1; norm_num)
  have hVy : suzukiVProduct S (y : ℝ) = suzukiVProduct S yr := by
    exact suzukiVProduct_natCeil_eq S (by simpa [yr] using hyceil)
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr := by
    exact suzukiVProduct_natCeil_eq S (by simpa [zr] using hzceil)
  have hcaseI :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        B0 + suzukiVProduct S yr *
          (finiteSourceLayer 1 2 N 3 + caseIIEndpointSigma11 K N (D : ℝ) σ) +
          suzukiVProduct S yr * caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
    rw [← hVy]
    convert hcaseIRaw using 1;
      simp only [caseIIEndpointSigma11, caseIIEndpointQD]; ring
  have hVratio : suzukiVProduct S yr ≤
      suzukiVProduct S zr * (Real.log zr / Real.log yr) *
        (1 + K / Real.log yr) := by
    have hratio := hlocal yr zr (by simpa [yr] using hyr2)
      (by simpa [yr, zr] using hyrzr)
    have hprod : suzukiVProduct S yr =
        suzukiVProduct S zr * suzukiLocalRatio S yr zr := by
      classical
      let A := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < yr)
      let B := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => yr ≤ (p : ℝ) ∧ (p : ℝ) < zr)
      let Cset := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < zr)
      have hdisj : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro p hpA hpB
        simp only [A, B, mem_filter] at hpA hpB
        linarith [hpA.2, hpB.2.1]
      have hunion : A ∪ B = Cset := by
        ext p
        simp only [A, B, Cset, Finset.mem_union, mem_filter]
        constructor
        · rintro (hpA | hpB)
          · exact ⟨hpA.1, hpA.2.trans_le (by simpa [yr, zr] using hyrzr)⟩
          · exact ⟨hpB.1, hpB.2.2⟩
        · intro hpC
          by_cases hp : (p : ℝ) < yr
          · exact Or.inl ⟨hpC.1, hp⟩
          · exact Or.inr ⟨hpC.1, le_of_not_gt hp, hpC.2⟩
      have hBne : (∏ p ∈ B, (1 - S.nu p)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        have hpP : p ∈ S.prodPrimes.primeFactors :=
          (mem_filter.mp hp).1
        exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p
          (Nat.prime_of_mem_primeFactors hpP)
          (Nat.mem_primeFactors.mp hpP).2.1))
      unfold suzukiVProduct suzukiLocalRatio
      change (∏ p ∈ A, (1 - S.nu p)) =
        (∏ p ∈ Cset, (1 - S.nu p)) *
          ∏ p ∈ B, (1 - S.nu p)⁻¹
      rw [← hunion, Finset.prod_union hdisj]
      rw [Finset.prod_inv_distrib]
      field_simp [hBne]
    rw [hprod]
    simpa [suzukiLocalRatio, mul_assoc] using
      (mul_le_mul_of_nonneg_left hratio (suzukiVProduct_pos S zr).le)
  have hlogRatio : Real.log zr / Real.log yr = 3 / s := by
    exact caseII_log_ratio_of_power_identities
      (D := (D : ℝ)) (y := yr) (z := zr) hD hs (by simp [yr]) (by simp [zr])
  rw [hlogRatio] at hVratio
  have hmain := mul_le_mul_of_nonneg_right hVratio hF
  have h11 := mul_le_mul_of_nonneg_right hVratio hSigma11
  have hq := mul_le_mul_of_nonneg_right hVratio hQD
  have hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
          caseIIRoundedTransportErr S H N (D : ℝ) yr zr
            d Δ σ C K B0 s := by
    unfold caseIIRoundedTransportErr
    calc
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
          B0 + suzukiVProduct S yr * finiteSourceLayer 1 2 N 3 +
            suzukiVProduct S yr * caseIIEndpointSigma11 K N (D : ℝ) σ +
            suzukiVProduct S yr *
              caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
        nlinarith [hcaseI]
      _ ≤ B0 +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) * finiteSourceLayer 1 2 N 3 +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) * caseIIEndpointSigma11 K N (D : ℝ) σ +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) *
              caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
        gcongr
      _ = suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
          (B0 + suzukiVProduct S zr *
            ((3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
              (3 / s) * (1 + K / Real.log yr) *
                caseIIEndpointSigma11 K N (D : ℝ) σ +
              (3 / s) * (1 + K / Real.log yr) *
                caseIIEndpointQD H N (D : ℝ) d Δ σ C K)) := by ring
  have hfinal := caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
    S hN hD hs hs3 (by linarith) hyz hyLower hyUpper hzceil hzr2 hlocal hendpoint
  simpa [yr, zr] using hfinal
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

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y z : ℕ} {σ C C1 K ΘK Δ d B0 s : ℝ}
    (hH : Section13HatContract H 2)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
    (hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (h3σ : 3 ≤ σ)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hy2 : 2 ≤ (y : ℝ))
    (hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3)
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ 3)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)))
    (hs1 : 1 < s) (hs3 : s ≤ 3)
    (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hsmall : (3 : ℝ) ^ d ≤ Real.log (D : ℝ))
    (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hClaim14_6_iii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3)
    (hLambdaCubic : lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3 ≤
      perturbation (D : ℝ) d 0 3 *
        lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s)
    (hP : 3 ≤ C * Real.exp (Real.sqrt K))
    (_hPE : 1 ≤ (C * Real.exp (Real.sqrt K)) *
      errorEnvelope H N (D : ℝ) d s) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      B0 + suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 N s +
          (C * Real.exp (Real.sqrt K)) *
            errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIConcreteRoundedRelativeBracketSourceLarge
              N (D : ℝ) d Δ σ K) := by

  let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let zr : ℝ := (D : ℝ) ^ (1 / s)
  have hs : 0 < s := zero_lt_one.trans hs1
  have hK0 : 0 ≤ K := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hF0 : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
  have hNm : (N - 1) % 2 = 0 := by
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
  have hF1 : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hSharp :=
    caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
      (σ := σ) (C := C) (C1 := C1) (K := K) (ΘK := ΘK)
      (Δ := Δ) (d := d) (B0 := B0) (s := s)
      hH hN hN2 hycube hyceil hyDhalf h3σ hD hDlarge hwy hy2 hyr2 hw2
      hEndpoint hnu hC hlog hSourceDomain hErrorTransport hIH
      hErrorThreshold hK hlocal hClaim14_6_ii hΔ0.le hCeilFull hT
      hClaim14_13 hs hs3 hyrzr hyz hyLower hyUpper hzceil hzr2
  have hPacket :=
    caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
      (S := S) (H := H) (N := N) (D := D) (z := z)
      (yr := yr) (zr := zr) (d := d) (Δ := Δ) (σ := σ)
      (C := C) (K := K) (B0 := B0) (s := s)
      hH hN hD hΔ0 hΔ1 h3σ hs1 hK0 hC hsmall hE hP rfl rfl
      (by simpa [zr] using hzceil)
  have hIntegral := caseIIRoundedIntegralPart_source_relative
    (H := H) (N := N) (D := (D : ℝ)) (yr := yr)
    (d := d) (Δ := Δ) (σ := σ) (C := C) (K := K) (s := s)
    rfl ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD) hs hC hK0
    hcut hClaim14_6_iii hLambdaCubic
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let E : ℝ := errorEnvelope H N (D : ℝ) d s
  let L : ℝ := (Real.log (D : ℝ)) ^ (-Δ)
  let R : ℝ := (1 + 3 * K / Real.log (D : ℝ)) *
    (1 - 1 / σ) ^ (1 - Δ) * perturbation (D : ℝ) d 0 3
  let C_end := caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K
  have hEndpointScaled :
      caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
          suzukiVProduct S (z : ℝ) *
            (K * 3 ^ 2 / (s * Real.log (D : ℝ))) ≤
        B0 + suzukiVProduct S (z : ℝ) *
          (P * E * L * R + P * E * L * C_end) := by
    calc
      _ ≤ B0 + suzukiVProduct S (z : ℝ) *
          (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
            P * E * L * C_end) := by
              simpa [P, E, L, C_end, yr, zr] using hPacket
      _ ≤ B0 + suzukiVProduct S (z : ℝ) *
          (P * E * L * R + P * E * L * C_end) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (suzukiVProduct_pos S (z : ℝ)).le
        exact add_le_add (by simpa [P, E, L, R] using hIntegral) le_rfl
  calc
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
        suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
          (caseIIRoundedTransportErr S H N (D : ℝ) yr zr
            d Δ σ C K B0 s + suzukiVProduct S (z : ℝ) *
              (K * 3 ^ 2 / (s * Real.log (D : ℝ)))) := by
        convert hSharp using 1; ring
    _ ≤ suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
          (B0 + suzukiVProduct S (z : ℝ) *
            (P * E * L * R + P * E * L * C_end)) := by
        linarith [hEndpointScaled]
    _ = B0 + suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 N s +
          (C * Real.exp (Real.sqrt K)) *
            errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ σ K) := by
      dsimp [P, E, L, R, C_end, caseIIConcreteRoundedRelativeBracketSourceLarge]
      ring
