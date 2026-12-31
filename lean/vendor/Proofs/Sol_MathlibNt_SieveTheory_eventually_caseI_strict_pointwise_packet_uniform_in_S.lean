/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.eventually_caseI_strict_pointwise_packet_uniform_in_S`, Prove2Me theorem da2f3485-63dd-5114-b84f-2d9cbd9c3854
  https://prove2.me/theorems/da2f3485-63dd-5114-b84f-2d9cbd9c3854
Submission 9567364a-2e3c-4295-8024-f4befffabf21 by bm,
  submitted 2026-12-23 07:38 UTC, accepted 2026-12-23 07:39 UTC.
Statement by bm, published 2026-12-23 07:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_eventually_caseI_strict_pointwise_packet_uniform_in_S`;
  35 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_309de128a3fd
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144IHInstantiation
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87Finite_5132f965aef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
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
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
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
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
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
end MathlibNt.SieveTheory.SwitchingPrinciple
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
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiFiniteContinuousLayers.KappaOneModel
/-- Suzuki's parity domains are upward closed. -/
private theorem parityDomain_mono {β : ℝ} {n : ℕ} {x y : ℝ}
    (hx : x ∈ KappaOneModel.parityDomain β n) (hxy : x ≤ y) :
    y ∈ KappaOneModel.parityDomain β n := by
  exact MathlibNt.SieveTheory.SwitchingPrinciple.parityDomain_upperClosed hx hxy
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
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
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
/-- A square global cutoff puts every Case-I carrier quotient above the threshold. -/
private theorem caseI_carrier_quotient_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D by nlinarith)
  have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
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
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000
private theorem caseI_carrier_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
  exact MathlibNt.SieveTheory.caseI_carrier_quotient_scale S hDmin hD hs
/-- A strict Case-I prime cutoff places the inherited coordinate above `s - 1`. -/
private theorem caseI_inheritedCoordinate_gt
    {D p : ℕ} {s : ℝ}
    (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    s - 1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / s) ∈ Set.Ioi 0 by exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have hsne : s ≠ 0 := ne_of_gt hs
  have : s < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    field_simp [hsne] at hloglt ⊢
    nlinarith
  linarith
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 2000000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_eventually_caseI_strict_pointwise_packet_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d) (hΔ0 : 0 < Δ)
    (hDmin : 2 ≤ Dmin) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
      2 ≤ N → s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) → 2 ≤ s →
      let σ := sourceSigma (D : ℝ) d
      CaseIErrorEnvelopeTransport S H N D d σ s →
      (∀ p ∈ S.prodPrimes.primeFactors, p.Prime) ∧
      CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s ∧
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) ∧
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
        finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
          finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p)) ∧
      CaseIErrorEnvelopeTransport S H N D d σ s ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        2 ≤ p ∧ 2 * p ≤ D) ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        Claim14_13PointwisePremise H N (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) := by
  filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hDsq
  intro S N s hN hspred hs
  dsimp only
  intro herror
  have hscale := caseI_carrier_scale S (σ := sourceSigma (D : ℝ) d)
    hDmin hDsq hs
  have hD1 : 1 < D := by
    have : 4 ≤ Dmin ^ 2 := by nlinarith
    omega
  have hprime : ∀ p ∈ S.prodPrimes.primeFactors, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp hpl hpu
    have hpCarrier : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
        (sourceSigma (D : ℝ) d) s := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpl, hpu⟩
    exact ⟨(hprime p hp).two_le,
      (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)⟩
  have hinherited : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    apply parityDomain_mono hspred
    exact (caseI_inheritedCoordinate_gt (hprime p hp'.1).two_le hD1
      (lt_of_lt_of_le (by norm_num) hs) hp'.2.2).le
  have hsource : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    obtain ⟨hp2, h2p⟩ := hceil p hp'.1 hp'.2.1 hp'.2.2
    have hrec := parityDomain_mono (hinherited p hp) (coordinate_bounds hp2 h2p).1
    exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
      hp2 h2p (hinherited p hp) hrec
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
    intro p hp _hpl hpu
    have hx0 : 0 < inheritedCoordinate D p :=
      lt_trans (by linarith : 0 < s - 1)
        (caseI_inheritedCoordinate_gt (hprime p hp).two_le hD1 (by linarith) hpu)
    exact (hH.positive _ _ hx0).le
  have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
    intro p hp hpl hpu
    obtain ⟨hp2, h2p⟩ := hceil p hp hpl hpu
    exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hΔ0
      (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
  exact ⟨hprime, hscale, hinherited, hsource, herror, hceil, hT, h1413⟩
