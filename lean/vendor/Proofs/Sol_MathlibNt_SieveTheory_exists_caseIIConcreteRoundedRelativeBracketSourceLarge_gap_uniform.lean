/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform`, Prove2Me theorem 26250c7e-12a2-5a8b-a119-74d90ede0475
  https://prove2.me/theorems/26250c7e-12a2-5a8b-a119-74d90ede0475
Submission 7d77073a-b2ea-4643-a051-e8ed83833083 by bm,
  submitted 2026-12-23 07:40 UTC, accepted 2026-12-23 07:41 UTC.
Statement by bm, published 2026-12-23 07:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform`;
  28 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIIExactRa_b834580875d2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145SourceParameters
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim146Quantitative
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma132Finit_865b865fc5ab
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseI_3351379a332a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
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
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- The cubic perturbation has linear excess when `3^d` is at most `log D`. -/
private lemma perturbation_three_le_one_add_seven_ratio
    {D d : ℝ} (hlog : 0 < Real.log D) (_hd : 0 ≤ d)
    (hsmall : 3 ^ d ≤ Real.log D) :
    perturbation D d 0 3 ≤ 1 + 7 * (3 ^ d / Real.log D) := by
  let x : ℝ := 3 ^ d / Real.log D
  have hx0 : 0 ≤ x := div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
  have hx1 : x ≤ 1 := (div_le_one hlog).2 hsmall
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hx3 : x ^ 3 ≤ x := by
    calc
      x ^ 3 = x ^ 2 * x := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_right hx2 hx0
      _ ≤ x := by nlinarith
  rw [perturbation]
  norm_num [Real.rpow_natCast]
  dsimp [x] at *
  nlinarith
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
/-- The real-power source bracket loses at least its linear tangent gap.
This is the weighted AM--GM (equivalently, concavity/Bernoulli) inequality. -/
private theorem rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbase0 : 0 ≤ 1 - 1 / σ := by
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ 1 - Δ by linarith) hΔ0.le hbase0 (show 0 ≤ (1 : ℝ) by norm_num)
    (show (1 - Δ) + Δ = 1 by ring)
  rw [Real.one_rpow, mul_one] at hamgm
  calc
    (1 - Δ) / σ = 1 - ((1 - Δ) * (1 - 1 / σ) + Δ * 1) := by
      field_simp [ne_of_gt hσ0]
      ring
    _ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := sub_le_sub_left hamgm 1
/-- For every positive source exponent parameter, Suzuki's exact cutoff is
strictly larger than one beyond the explicit threshold `exp (exp 1)`. -/
private theorem sourceSigma_gt_one_of_large
    {D d : ℝ} (hd : 0 < d) (hD : Real.exp (Real.exp 1) ≤ D) :
    1 < sourceSigma D d := by
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 1)).trans_le hD
  have hlogExp : Real.exp 1 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog1 : 1 ≤ Real.log D := (le_of_lt hexp1).trans hlogExp
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hlog27pos : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
  have hinnerpos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    positivity
  have hinnerexp : Real.exp 1 < Real.log (27 * D) := by
    rw [hlog27D]
    linarith
  have hll1 : 1 < Real.log (Real.log (27 * D)) :=
    (Real.lt_log_iff_exp_lt hinnerpos).2 hinnerexp
  have hfirst1 : 1 ≤ (Real.log D) ^ (1 / d) :=
    Real.one_le_rpow hlog1 (one_div_nonneg.mpr hd.le)
  have hfirstpos : 0 < (Real.log D) ^ (1 / d) := by positivity
  rw [sourceSigma]
  calc
    1 ≤ (Real.log D) ^ (1 / d) := hfirst1
    _ < (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hll1 hfirstpos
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
/-- Cancellation of the positive source coordinate converts source (13.13)
into the unweighted form consumed by the `Σ₁₁` endpoint.  The same `C` remains
uniform in `M` and `x`. -/
private theorem finiteSourceLayer_le_uniform_mul_hat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
      1 ≤ M →
      0 < x →
      x ∈ KappaOneModel.parityDomain 2 M →
      finiteSourceLayer 1 2 M x ≤
        C * (x * H.T (ErrorSign.ofDepth M) x) := by
  obtain ⟨C, hC, hmajor⟩ := hbridge
  refine ⟨C, hC, ?_⟩
  intro M x hM hx hxdom
  apply le_of_mul_le_mul_left _ hx
  calc
    x * finiteSourceLayer 1 2 M x ≤
        C * x ^ 2 * H.T (ErrorSign.ofDepth M) x := hmajor M x hM hxdom
    _ = x * (C * (x * H.T (ErrorSign.ofDepth M) x)) := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
/-- Uniform-in-depth bounds for the two finite source layers occurring in the
Case-II algebraic endpoint coefficient. -/
private theorem caseII_endpoint_source_layers_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ L3 L2 : ℝ, 0 ≤ L3 ∧ 0 ≤ L2 ∧
      ∀ N : ℕ, Odd N → 3 ≤ N →
        finiteSourceLayer 1 2 N 3 ≤ L3 ∧
        finiteSourceLayer 1 2 (N - 1) 2 ≤ L2 := by
  obtain ⟨C, hC, hfinite⟩ :=
    finiteSourceLayer_le_uniform_mul_hat (lemma132_finiteLayerHatUniform_slack hH)
  let L3 : ℝ := C * (3 * max (H.T .plus 3) (H.T .minus 3))
  let L2 : ℝ := C * (2 * max (H.T .plus 2) (H.T .minus 2))
  have hT3p : 0 ≤ H.T .plus 3 := (hH.positive .plus 3 (by norm_num)).le
  have hT3m : 0 ≤ H.T .minus 3 := (hH.positive .minus 3 (by norm_num)).le
  have hT2p : 0 ≤ H.T .plus 2 := (hH.positive .plus 2 (by norm_num)).le
  have hT2m : 0 ≤ H.T .minus 2 := (hH.positive .minus 2 (by norm_num)).le
  refine ⟨L3, L2, ?_, ?_, ?_⟩
  · dsimp [L3]
    positivity
  · dsimp [L2]
    positivity
  · intro N hN hN3
    have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
    have hpredmod : (N - 1) % 2 = 0 := by omega
    have h3dom : (3 : ℝ) ∈ KappaOneModel.parityDomain 2 N := by
      rw [KappaOneModel.parityDomain, if_pos hNmod]
      norm_num
    have h2dom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 (N - 1) := by
      rw [KappaOneModel.parityDomain, if_neg (by omega : (N - 1) % 2 ≠ 1)]
      norm_num
    have h3 := hfinite N 3 (by omega) (by norm_num) h3dom
    have h2 := hfinite (N - 1) 2 (by omega) (by norm_num) h2dom
    have hsign3 :
        H.T (ErrorSign.ofDepth N) 3 ≤ max (H.T .plus 3) (H.T .minus 3) := by
      cases ErrorSign.ofDepth N with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hsign2 :
        H.T (ErrorSign.ofDepth (N - 1)) 2 ≤
          max (H.T .plus 2) (H.T .minus 2) := by
      cases ErrorSign.ofDepth (N - 1) with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    constructor
    · calc
        finiteSourceLayer 1 2 N 3 ≤ C * (3 * H.T (ErrorSign.ofDepth N) 3) := h3
        _ ≤ L3 := by
          dsimp [L3]
          gcongr
    · calc
        finiteSourceLayer 1 2 (N - 1) 2 ≤
            C * (2 * H.T (ErrorSign.ofDepth (N - 1)) 2) := h2
        _ ≤ L2 := by
          dsimp [L2]
          gcongr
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
open Filter Finset MeasureTheory Set Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3600000
private theorem sourceLargeLog_core_decay
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧ ∀ (C1 K D : ℝ),
      C1min ≤ C1 → 2 ≤ K → 2 ≤ D → C1 * K ^ Θ < Real.log D →
      M * K ^ 2 * sourceSigma D d ^ 2 * (Real.log D) ^ (Δ - 1) ≤
        5 * (1 - Δ) / 32 := by
  let β : ℝ := 1 - Δ
  have hβ : 0 < β := sub_pos.mpr hsrc.hDelta_lt
  have hd : 0 < d := hsrc.d_pos
  have hΘ : 0 < Θ := hsrc.hTheta_pos
  let η : ℝ := β - (2 / Θ + 3 / d)
  have hη : 0 < η := by
    dsimp [η, β]
    linarith [hsrc.h14_4]
  let B : ℝ := max 1 (128 * M / (5 * β))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  let Xpow : ℝ := B ^ (1 / η)
  have hXpow0 : 0 ≤ Xpow := Real.rpow_nonneg hB0.le _
  have hdom0 :=
    (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 / d by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
  let C1min : ℝ := max (max 2 (Real.log 27)) (max Xlog Xpow)
  have hC1 : 1 ≤ C1min := by
    exact (show (1 : ℝ) ≤ 2 by norm_num).trans
      ((le_max_left 2 (Real.log 27)).trans (le_max_left _ _))
  refine ⟨C1min, hC1, ?_⟩
  intro C1 K D hC1C hK hD2 hlarge
  let x : ℝ := Real.log D
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
  have hxC1 : C1 < x := by
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hC1.trans hC1C))
      _ < x := by simpa [x] using hlarge
  have hxMin : C1min < x := hC1C.trans_lt hxC1
  have hx2 : 2 < x :=
    (le_max_left 2 (Real.log 27)).trans_lt
      ((le_max_left (max 2 (Real.log 27)) _).trans_lt hxMin)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog27x : Real.log 27 ≤ x :=
    (le_max_right 2 (Real.log 27)).trans
      ((le_max_left (max 2 (Real.log 27)) _).trans hxMin.le)
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hinner_le : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinner_pos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hll_le : Real.log (Real.log (27 * D)) ≤ 2 * Real.log x := by
    have h := Real.strictMonoOn_log.monotoneOn hinner_pos
      (show 0 < 2 * x by positivity) hinner_le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx0)] at h
    have hlog2 : Real.log 2 ≤ Real.log x :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hx0 hx2.le
    linarith
  have hlogdom : (Real.log x) ^ 2 ≤ x ^ (1 / d) := by
    have hXlogMin : Xlog ≤ C1min :=
      (le_max_left Xlog Xpow).trans (le_max_right _ _)
    have h := hXlog x (hXlogMin.trans hxMin.le)
    change |Real.log x ^ (2 : ℝ)| ≤ 1 * |x ^ (1 / d)| at h
    rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h
    exact h
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := by
    have hinner1 : 1 ≤ Real.log (27 * D) := by
      rw [hlog27D]
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      linarith
    exact Real.log_nonneg hinner1
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hllsq : Real.log (Real.log (27 * D)) ^ 2 ≤
      4 * (Real.log x) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (Real.log (27 * D)) - 2 * Real.log x)]
  have hsigSq : sourceSigma D d ^ 2 ≤ 4 * x ^ (3 / d) := by
    calc
      sourceSigma D d ^ 2 =
          (x ^ (1 / d)) ^ 2 * Real.log (Real.log (27 * D)) ^ 2 := by
        simp only [sourceSigma, x]
        ring
      _ ≤ (x ^ (1 / d)) ^ 2 * (4 * (Real.log x) ^ 2) := by
        gcongr
      _ ≤ (x ^ (1 / d)) ^ 2 * (4 * x ^ (1 / d)) := by
        gcongr
      _ = 4 * x ^ (3 / d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        calc
          x ^ (1 / d * (2 : ℝ)) * (4 * x ^ (1 / d)) =
              4 * (x ^ (1 / d * 2) * x ^ (1 / d)) := by ring
          _ = 4 * x ^ (1 / d * 2 + 1 / d) := by rw [Real.rpow_add hx0]
          _ = 4 * x ^ (3 / d) := by congr 2; ring
  have hKTheta : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hC1.trans hC1C) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKTheta.le
      (show 0 ≤ 2 / Θ by positivity)
    calc
      K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
        rw [← Real.rpow_mul hK0.le]
        have : Θ * (2 / Θ) = 2 := by field_simp
        rw [this, Real.rpow_two]
      _ ≤ x ^ (2 / Θ) := hpow
  have hprod : K ^ 2 * sourceSigma D d ^ 2 ≤
      4 * x ^ (2 / Θ + 3 / d) := by
    calc
      K ^ 2 * sourceSigma D d ^ 2 ≤
          x ^ (2 / Θ) * (4 * x ^ (3 / d)) :=
        mul_le_mul hKsq hsigSq (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = 4 * x ^ (2 / Θ + 3 / d) := by
        calc
          x ^ (2 / Θ) * (4 * x ^ (3 / d)) =
              4 * (x ^ (2 / Θ) * x ^ (3 / d)) := by ring
          _ = 4 * x ^ (2 / Θ + 3 / d) := by rw [Real.rpow_add hx0]
  have hdecay : x ^ (-η) ≤ 1 / B := by
    have hXpowMin : Xpow ≤ C1min :=
      (le_max_right Xlog Xpow).trans (le_max_right _ _)
    have hXpowx : Xpow ≤ x := hXpowMin.trans hxMin.le
    have hp := Real.rpow_le_rpow hXpow0 hXpowx hη.le
    have hpId : Xpow ^ η = B := by
      dsimp [Xpow]
      rw [← Real.rpow_mul hB0.le]
      have : (1 / η) * η = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hpId] at hp
    have hxη : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le]
    simpa only [one_div] using one_div_le_one_div_of_le hB0 hp
  have hpowid :
      x ^ (2 / Θ + 3 / d) * x ^ (Δ - 1) = x ^ (-η) := by
    rw [← Real.rpow_add hx0]
    congr 1
    dsimp [η, β]
    ring
  have hMB : 4 * M / B ≤ 5 * β / 32 := by
    have hcoef : 128 * M / (5 * β) ≤ B := le_max_right _ _
    have hscaled := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ 5 * β / 32 by positivity)
    have hBpos : 0 < B := hB0
    apply (div_le_iff₀ hBpos).2
    calc
      4 * M = (128 * M / (5 * β)) * (5 * β / 32) := by
        field_simp
        ring
      _ ≤ B * (5 * β / 32) := hscaled
    nlinarith
  change M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) ≤ _
  calc
    M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) =
        M * (K ^ 2 * sourceSigma D d ^ 2) * x ^ (Δ - 1) := by ring
    _ ≤ M * (4 * x ^ (2 / Θ + 3 / d)) * x ^ (Δ - 1) := by
      gcongr
    _ = 4 * M * x ^ (-η) := by rw [← hpowid]; ring
    _ ≤ 4 * M * (1 / B) := by gcongr
    _ = 4 * M / B := by ring
    _ ≤ 5 * (1 - Δ) / 32 := by simpa [β] using hMB
private theorem perturbation_three_le_one_add_seven_ratio_sourceLarge
    {D d : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hsmall : 3 ^ d ≤ Real.log D) :
    perturbation D d 0 3 ≤ 1 + 7 * (3 ^ d / Real.log D) := by
  exact perturbation_three_le_one_add_seven_ratio hlog hd hsmall
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology Asymptotics
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 3600000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K : ℝ) (N D : ℕ),
        C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Odd N → 3 ≤ N →
        27 * (1 - Δ) / (32 * sourceSigma (D : ℝ) d) ≤
          1 - caseIIConcreteRoundedRelativeBracketSourceLarge
            N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K := by
  obtain ⟨L3, L2, hL3, hL2, hLayers⟩ := caseII_endpoint_source_layers_uniform hH
  let rΔ : ℝ := ((3 : ℝ) / 2) ^ Δ
  let p : ℝ := 3 ^ d
  let J : ℝ := 3 + 28 * p
  let M : ℝ := 9 * L3 + 72 * L2 + 864 * rΔ + 27 + J
  have hr0 : 0 ≤ rΔ := by dsimp [rΔ]; positivity
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨Cdec, hCdec, hdec⟩ := sourceLargeLog_core_decay hsrc M hM0
  let C1min : ℝ := max Cdec (max (Real.exp 1) p)
  have hCmin : 1 ≤ C1min := hCdec.trans (le_max_left _ _)
  refine ⟨C1min, hCmin, ?_⟩
  intro C1 K N D hC1 hK hD hlarge hN hN3
  let x : ℝ := Real.log (D : ℝ)
  let σ : ℝ := sourceSigma (D : ℝ) d
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hx0 : 0 < x := by simpa [x] using Real.log_pos hDreal1
  have hCdecC : Cdec ≤ C1 := (le_max_left _ _).trans hC1
  have hxC : C1 < x := by
    have hK0 : 0 < K := by linarith
    have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hsrc.hTheta_pos.le
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hCmin.trans hC1))
      _ < x := by simpa [x] using hlarge
  have hxExp : Real.exp 1 < x :=
    ((le_max_left (Real.exp 1) p).trans (le_max_right Cdec _)).trans_lt
      (hC1.trans_lt hxC)
  have hxp : p < x :=
    ((le_max_right (Real.exp 1) p).trans (le_max_right Cdec _)).trans_lt
      (hC1.trans_lt hxC)
  have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hxExp.le
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hCmin.trans hC1) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hTheta1 : 1 ≤ Θ := hsrc.one_le_theta
  have hKlePow : K ≤ K ^ Θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK1 hTheta1
  have hKx : K ≤ x := hKlePow.trans hKΘ.le
  have hfac : 1 + 3 * K / x ≤ 4 := by
    have hratio : K / x ≤ 1 := (div_le_one hx0).2 hKx
    calc
      1 + 3 * K / x = 1 + 3 * (K / x) := by ring
      _ ≤ 1 + 3 * 1 := by gcongr
      _ = 4 := by norm_num
  have hfac0 : 0 ≤ 1 + 3 * K / x := by positivity
  have hDexp : Real.exp (Real.exp 1) ≤ (D : ℝ) := by
    apply (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (D : ℝ))).mp
    simpa [x] using hxExp.le
  have hσ1 : 1 < σ := by
    simpa [σ, sourceSigma, SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma] using
      SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma_gt_one_of_large hsrc.d_pos hDexp
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hc0 : 0 ≤ c := by
    dsimp [c]
    apply Real.rpow_nonneg
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ1.le
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply Real.rpow_le_one
    · rw [sub_nonneg, div_le_one hσ0]
      exact hσ1.le
    · linarith [one_div_pos.mpr hσ0]
    · linarith [hsrc.hDelta_lt]
  have hpow0 : 0 ≤ x ^ (Δ - 1) := Real.rpow_nonneg hx0.le _
  have hinvpow : x⁻¹ ≤ x ^ (Δ - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hsrc.hDelta_pos])
  obtain ⟨hLayer3, hLayer2⟩ := hLayers N hN hN3
  have hNm : (N - 1) % 2 = 0 := by
    have := Nat.odd_iff.mp hN
    omega
  have hLayer2nonneg : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hA0 :
      caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K ≤
        9 * K * L3 + 72 * K ^ 2 * σ * L2 := by
    unfold caseIIAlgebraicEndpointCoeffSourceLarge
    change 9 * K * finiteSourceLayer 1 2 N 3 +
      18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ _
    have hfirst : 9 * K * finiteSourceLayer 1 2 N 3 ≤ 9 * K * L3 := by
      exact mul_le_mul_of_nonneg_left hLayer3 (by positivity)
    have hsecond :
        18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤
          72 * K ^ 2 * σ * L2 := by
      calc
        _ ≤ 18 * K ^ 2 * σ * 4 * L2 := by
          have hpos : 0 ≤ 18 * K ^ 2 * σ := by positivity
          have hterm2 : (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ 4 * L2 :=
            mul_le_mul hfac hLayer2 hLayer2nonneg (by norm_num : (0 : ℝ) ≤ 4)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm2 hpos
        _ = 72 * K ^ 2 * σ * L2 := by ring
    exact add_le_add hfirst hsecond
  have hQ :
      caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K ≤
        864 * K ^ 2 * rΔ := by
    unfold caseIIQDRelativeEndpointCoeffSourceLarge
    change 216 * K ^ 2 * (1 + 3 * K / x) * ((3 : ℝ) / 2) ^ Δ ≤ _
    calc
      _ ≤ 216 * K ^ 2 * 4 * rΔ := by gcongr
      _ = 864 * K ^ 2 * rΔ := by ring
  have hbaseUnit : 1 ≤ K * σ := by
    calc
      1 ≤ σ := hσ1.le
      _ ≤ K * σ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 hσ0.le
  have hKsigma : K * σ ≤ K ^ 2 * σ ^ 2 := by
    calc
      K * σ = (K * σ) * 1 := by ring
      _ ≤ (K * σ) * (K * σ) :=
        mul_le_mul_of_nonneg_left hbaseUnit (mul_nonneg hK0.le hσ0.le)
      _ = K ^ 2 * σ ^ 2 := by ring
  let T : ℝ := K ^ 2 * σ ^ 2 * x ^ (Δ - 1)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hEndScaled :
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
        (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by
    unfold caseIIEndpointRelativeCoeffSourceLarge
    change (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
      σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
      27 * K * x ^ (Δ - 1)) * σ ≤ _
    have h0 : 9 * K * L3 * x ^ (Δ - 1) * σ ≤ 9 * L3 * T := by
      dsimp [T]
      have hL3pos : 0 ≤ 9 * L3 * x ^ (Δ - 1) := by positivity
      calc
        9 * K * L3 * x ^ (Δ - 1) * σ = (9 * L3 * x ^ (Δ - 1)) * (K * σ) := by ring
        _ ≤ (9 * L3 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma hL3pos
        _ = 9 * L3 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    have h1 : 72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ = 72 * L2 * T := by
      dsimp [T]
      ring
    have hqinv :
        σ * (864 * K ^ 2 * rΔ) / x * σ ≤ 864 * rΔ * T := by
      rw [div_eq_mul_inv]
      dsimp [T]
      have h864pos : 0 ≤ 864 * rΔ * K ^ 2 * σ ^ 2 := by positivity
      calc
        σ * (864 * K ^ 2 * rΔ) * x⁻¹ * σ =
            864 * rΔ * K ^ 2 * σ ^ 2 * x⁻¹ := by ring
        _ ≤ 864 * rΔ * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow h864pos
        _ = 864 * rΔ * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    have h2 : 27 * K * x ^ (Δ - 1) * σ ≤ 27 * T := by
      dsimp [T]
      have h27pos : 0 ≤ 27 * x ^ (Δ - 1) := by positivity
      calc
        27 * K * x ^ (Δ - 1) * σ = (27 * x ^ (Δ - 1)) * (K * σ) := by ring
        _ ≤ (27 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma h27pos
        _ = 27 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    calc
      (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
          σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
          27 * K * x ^ (Δ - 1)) * σ =
        caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) * σ +
          σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by ring
      _ ≤ (9 * K * L3 + 72 * K ^ 2 * σ * L2) * x ^ (Δ - 1) * σ +
          σ * (864 * K ^ 2 * rΔ) / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by
        gcongr
      _ = 9 * K * L3 * x ^ (Δ - 1) * σ +
          72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ +
          σ * (864 * K ^ 2 * rΔ) / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by ring
      _ ≤ 9 * L3 * T + 72 * L2 * T + 864 * rΔ * T + 27 * T := by
        exact add_le_add (add_le_add (add_le_add h0 h1.le) hqinv) h2
      _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by ring
  have hpLog : 3 ^ d ≤ Real.log (D : ℝ) := by simpa [p, x] using hxp.le
  have hpert := perturbation_three_le_one_add_seven_ratio_sourceLarge
    (D := (D : ℝ)) (d := d) (by simpa [x] using hx0) hsrc.d_pos.le hpLog
  let fac : ℝ := 1 + 3 * K / x
  have hmainPert : fac * c * perturbation (D : ℝ) d 0 3 ≤
      fac * c * (1 + 7 * (p / x)) := by
    exact mul_le_mul_of_nonneg_left hpert (mul_nonneg hfac0 hc0)
  have hexcess : fac * (1 + 7 * (p / x)) - 1 ≤ J * K / x := by
    have hxinv0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    have hxinv1 : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).2 hx1
    have hcross : x⁻¹ * x⁻¹ ≤ x⁻¹ := mul_le_of_le_one_left hxinv0 hxinv1
    dsimp [fac, J]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hcros := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ 21 * K * p by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hK1 (show 0 ≤ 7 * p by positivity)]
  have hIntegral :
      ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
        J * T := by
    have hraw :
        (1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c ≤ J * K / x := by
      calc
        _ ≤ fac * c * (1 + 7 * (p / x)) - c := by
          simpa [fac] using sub_le_sub_right hmainPert c
        _ = c * (fac * (1 + 7 * (p / x)) - 1) := by ring
        _ ≤ fac * (1 + 7 * (p / x)) - 1 := by
          apply mul_le_of_le_one_left _ hc1
          have hfac1 : 1 ≤ fac := by
            have : 0 ≤ 3 * K / x := by positivity
            dsimp [fac]; linarith
          have hsecond1 : 1 ≤ 1 + 7 * (p / x) := by
            have : 0 ≤ 7 * (p / x) := by positivity
            linarith
          have := mul_le_mul hfac1 hsecond1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
          nlinarith
        _ ≤ J * K / x := hexcess
    have hs := mul_le_mul_of_nonneg_right hraw hσ0.le
    dsimp [T]
    calc
      ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
          (J * K / x) * σ := hs
      _ = J * (K * σ) * x⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ J * (K ^ 2 * σ ^ 2) * x⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsigma (by positivity)) (by positivity)
      _ ≤ J * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow (by positivity)
      _ = J * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
  have hTotalScaled :
      (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
        ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ ≤
          M * T := by
    have hEnd2 : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
        (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := hEndScaled
    have hInt2 : ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤ J * T := hIntegral
    calc
      (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
        ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ =
        caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ := by ring
      _ ≤ (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T + J * T := add_le_add hEnd2 hInt2
      _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27 + J) * T := by ring
      _ = M * T := by rfl
  have hCore := hdec C1 K (D : ℝ) hCdecC hK hDreal hlarge
  have hCore' : M * T ≤ 5 * (1 - Δ) / 32 := by
    have hTotal : M * T = M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := by
      dsimp [T]
      ring
    have hCoreRe : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) ≤ 5 * (1 - Δ) / 32 := by
      have hd1 : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) = M * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := by ring
      rw [hd1]
      exact hCore
    rw [hTotal]
    exact hCoreRe
  have hExcess :
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
        5 * (1 - Δ) / (32 * σ) := by
    apply (le_div_iff₀ (show 0 < 32 * σ by positivity)).2
    nlinarith [hTotalScaled.trans hCore']
  have hGap : (1 - Δ) / σ ≤ 1 - c := by
    simpa [c] using rpow_contraction_gap
      hsrc.hDelta_pos hsrc.hDelta_lt hσ1
  change 27 * (1 - Δ) / (32 * σ) ≤
    1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 +
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K)
  have ht : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
        5 * (1 - Δ) / (32 * σ) := hExcess
  calc
    27 * (1 - Δ) / (32 * σ) = (1 - Δ) / σ - 5 * (1 - Δ) / (32 * σ) := by ring
    _ ≤ 1 - c - 5 * (1 - Δ) / (32 * σ) := by linarith [hGap]
    _ ≤ 1 - c - (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K + ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) := by linarith [ht]
    _ = 1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 + caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by ring
