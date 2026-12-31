/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even`, Prove2Me theorem 311d5cbe-275c-5a8c-a933-89e5ed0f7391
  https://prove2.me/theorems/311d5cbe-275c-5a8c-a933-89e5ed0f7391
Submission 1298fb11-ea42-4e2e-ba87-9ba3dad3a76a by bm,
  submitted 2026-12-23 07:38 UTC, accepted 2026-12-23 07:39 UTC.
Statement by bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even`;
  74 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Small_96c9f1e1084a
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Sourc_53c6a420d106
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteAbel
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOneAllD
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144CaseIIFinalProducer
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Expli_84ed73e343ba
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Movin_6510ac96c0af
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144NoDminMovingBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Sigma12NatCeil
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13HatLayersKappaOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSection13Pair_90ff9d4cdfc2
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
/-- The source parity in `E_N` is exact. -/
private theorem errorEnvelope_odd {N : ℕ} (hN : Odd N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_odd hN,
    Section13HatLayers.T]
/-- The shared exponential base is positive on every source range below. -/
private lemma errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)
/-- Positivity of `E_N` from the currently available finite/Section-13 layer
positivity data. -/
private theorem errorEnvelope_nonneg
    (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
    (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    0 ≤ errorEnvelope H N D d s := by
  unfold errorEnvelope
  have hbase : 0 ≤ 1 + s ^ d / Real.log D := (errorBase_pos hD hs).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT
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
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
@[simp] private theorem suzukiActualT_one (S : BoundingSieve) (D z : ℕ) :
    suzukiActualT S 1 D z = suzukiSourceV S 1 D z := rfl
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
/-- The integral cubic source condition is the real cubic-root lower cutoff. -/
private theorem roundedBaseOne_cube_carrier_iff (D p : ℕ) :
    D ≤ p ^ 3 ↔ (D : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
  exact cube_carrier_bridge D p
/-- The strict Euler suffix identity needed to identify the source summands
with the summands in the real-cutoff Suzuki `V₁`. -/
private theorem roundedBaseOne_V_mul_localRatio_eq_sourceEuler
    (S : BoundingSieve) {p : ℕ} {x : ℝ} (hpx : (p : ℝ) < x) :
    suzukiVProduct S x * suzukiLocalRatio S (p : ℝ) x =
      sourceDiscreteEuler S p := by
  exact suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpx
/-- Exact strict-carrier bridge from source `V₁` at a natural ceiling to
Suzuki's unnormalized real-cutoff `V₁`. -/
private theorem roundedBaseOne_sourceV_one_eq_realVOne
    (S : BoundingSieve) {D z : ℕ} {x : ℝ} (hz : z = ⌈x⌉₊) :
    suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 x := by
  classical
  rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne,
    suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
  norm_num
  apply Finset.sum_congr
  · ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter, hz, Nat.lt_ceil,
      roundedBaseOne_cube_carrier_iff, and_assoc, and_comm]
  · intro p hp
    have hpx : (p : ℝ) < x := (Finset.mem_filter.mp hp).2.2
    symm
    have hratio :
        (∏ q ∈ S.prodPrimes.primeFactors.filter (fun q : ℕ =>
          p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q))⁻¹ =
          suzukiLocalRatio S (p : ℝ) x := by
      unfold suzukiLocalRatio
      rw [← Finset.prod_inv_distrib]
      congr 2
      ext q
      simp
    rw [hratio]
    calc
      suzukiVProduct S x * (S.nu p * suzukiLocalRatio S (p : ℝ) x) =
          S.nu p * (suzukiVProduct S x * suzukiLocalRatio S (p : ℝ) x) := by ring
      _ = S.nu p * sourceDiscreteEuler S p := by
        rw [roundedBaseOne_V_mul_localRatio_eq_sourceEuler S hpx]
/-- Strict real cutoffs are unchanged by replacing the cutoff by its natural
ceiling, even though the cast ceiling is generally not the real cutoff. -/
private theorem roundedBaseOne_V_natCeil_eq_real
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  exact SwitchingPrinciple.suzukiVProduct_natCeil_eq S hz
/-- Sharp source-native base-one estimate at
`z = ceil(D^(1/s))`.  All cutoff transport is by equality of strict finite
carriers; no cast-ceiling/root equality and no cutoff error are used. -/
private theorem suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
    {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hD : 1 < (D : ℝ)) (hs : 0 < s) (hs3 : s ≤ 3)
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
      (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
  have hbase :
      suzukiVOne S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) ≤
        suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
          (finiteSourceLayer 1 2 1 s + K * (2 + 1) ^ 2 /
            (s * Real.log (D : ℝ))) := by
    exact suzukiVOne_le_V_mul_fOne_add_localError
      (S := S) (D := (D : ℝ)) (β := (2 : ℝ))
      (z := (D : ℝ) ^ (1 / s)) (s := s) (K := K)
      hD (by norm_num) hs (by norm_num at hs3 ⊢; exact hs3)
      rfl hroot2 hK hlocal
  rw [roundedBaseOne_sourceV_one_eq_realVOne S hz]
  rw [roundedBaseOne_V_natCeil_eq_real S hz]
  convert hbase using 1; ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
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
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
/-- The depth-one source layer vanishes when every natural below the strict
cutoff satisfies the cubic source bound. -/
private theorem suzukiSourceV_one_eq_zero_of_cube_lt_below
    (S : BoundingSieve) {D z : ℕ}
    (hCube : ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S 1 D z = 0 := by
  rw [suzukiSourceV_one]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpSupport, hDp⟩
  have hpz : p < z := (Finset.mem_filter.mp hpSupport).2
  exact (not_lt_of_ge hDp (hCube p hpz)).elim
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The actual `N = 1` source-native base estimate at the natural ceiling.
The genuine odd parity domain and the base support range `s ≤ 3` are kept as
separate hypotheses; no
real-cutoff/cast-ceiling equality is used. -/
private theorem lemma14_4_base_one_natCeil
    {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hD : 1 < (D : ℝ))
    (hdom : s ∈ suzukiParityDomainOne 2 1)
    (hs3 : s ≤ 3)
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
  have hs : 0 < s := by
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain] at hdom
    linarith
  exact suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
    hz hD hs hs3 hroot2 hK hlocal
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- At depth one the finite continuous source layer is the literal initial
function `(3-s)/s` throughout the low strip. -/
private theorem finiteSourceLayer_one_eq_lowStrip {s : ℝ} (hs3 : s ≤ 3) :
    finiteSourceLayer 1 2 1 s = (3 - s) / s := by
  simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
    intervalIntegral.integral_const]
  norm_num at hs3 ⊢
  rw [min_eq_left hs3]
  rw [div_eq_mul_inv, mul_comm]
/-- The Section 13 plus-hat initial condition at `β=2`, written in the
normalization occurring in the depth-one error envelope. -/
private theorem section13Hat_plus_initial_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 0 < s) (hs3 : s ≤ 3) :
    H.Tplus s = 1 / s ^ 2 := by
  have hi := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  simp only [weightedHat, Section13HatLayers.T] at hi
  norm_num at hi
  apply (mul_left_cancel₀ (sq_pos_of_pos hs).ne')
  calc
    s ^ 2 * H.Tplus s = 1 := hi
    _ = s ^ 2 * (1 / s ^ 2) := by field_simp
/-- On the low strip the exact hat initial value gives the uniform lower bound
`1/s` for the depth-one production error envelope. -/
private theorem one_div_le_errorEnvelope_one_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D d s : ℝ} (hD : 1 < D) (hs : 0 < s) (hs3 : s ≤ 3) :
    1 / s ≤ errorEnvelope H 1 D d s := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hp : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le _) hlog.le
    linarith
  have hrpow : 1 ≤ (1 + s ^ d / Real.log D) ^ s := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hs.le
  rw [errorEnvelope_odd (by decide : Odd 1),
    section13Hat_plus_initial_lowStrip hH hs hs3]
  calc
    1 / s = 1 * (1 / s) := by ring
    _ ≤ (1 + s ^ d / Real.log D) ^ s * (1 / s) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = (1 + s ^ d / Real.log D) ^ s * s * (1 / s ^ 2) := by
      field_simp [hs.ne']
/-- The Euler product multiplying both base-one brackets is nonnegative. -/
private theorem suzukiVProduct_nonneg (S : BoundingSieve) (x : ℝ) :
    0 ≤ suzukiVProduct S x := by
  exact (suzukiVProduct_pos S x).le
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1600000
/-- The Euler product decreases when its cutoff increases. -/
private theorem suzukiVProduct_mono_antitone
    (S : BoundingSieve) {x y : ℝ} (hxy : x ≤ y) :
    suzukiVProduct S y ≤ suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  simp only [Finset.prod_filter]
  apply Finset.prod_le_prod
  · intro p hp
    split_ifs
    · have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
    · norm_num
  · intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
    by_cases hpy : (p : ℝ) < y
    · by_cases hpx : (p : ℝ) < x
      · simp [hpy, hpx]
      · simp [hpy, hpx]
        exact (S.nu_pos_of_prime p hpprime hpdiv).le
    · have hnpx : ¬ (p : ℝ) < x := fun hpx => hpy (hpx.trans_le hxy)
      simp [hpy, hnpx]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
open Asymptotics
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The moving source cutoff is positive already for every natural `q ≥ 2`;
no eventual threshold is needed in the finite quotient branch. -/
private theorem sourceSigma_pos_of_nat_two_le
    {q : ℕ} {d : ℝ} (hq : 2 ≤ q) :
    0 < sourceSigma (q : ℝ) d := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have harg : 0 < 27 * (q : ℝ) := by positivity
  have hexp : Real.exp 1 < 27 * (q : ℝ) := by
    refine Real.exp_one_lt_d9.trans ?_
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have honeLog : 1 < Real.log (27 * (q : ℝ)) :=
    (Real.lt_log_iff_exp_lt harg).2 hexp
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos hlogq _) (Real.log_pos honeLog)
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Above the initial strip, the depth-one continuous source layer vanishes. -/
private theorem finiteSourceLayer_one_eq_zero_of_three_le
    {s : ℝ} (hs3 : 3 ≤ s) :
    finiteSourceLayer 1 2 1 s = 0 := by
  simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
    intervalIntegral.integral_const]
  norm_num at hs3 ⊢
  rw [min_eq_right hs3]
  ring
  exact Or.inr trivial
/-- At a power cutoff with exponent strictly above three, the actual depth-one
source is empty: every natural below the cutoff has cube strictly below `D`. -/
private theorem suzukiActualT_one_natCeil_eq_zero_of_three_lt
    (S : BoundingSieve) {D : ℕ} {s : ℝ}
    (hD : 1 ≤ D) (hs3 : 3 < s) :
    suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ = 0 := by
  rw [suzukiActualT_one]
  apply suzukiSourceV_one_eq_zero_of_cube_lt_below
  intro p hp
  have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hs0 : 0 < (3 : ℝ) := by norm_num
  have hcut : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_one_div_mono_of_le hDreal hs0 hs3.le
  have hroot0 : 0 < (D : ℝ) ^ (1 / s) := by positivity
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) := by
    rw [← Nat.lt_ceil]
    exact hp
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
    hpRoot.trans_le hcut
  by_cases hp0 : p = 0
  · subst p
    simp
    omega
  have hpReal0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
  have hDpos : 0 < (D : ℝ) := lt_of_lt_of_le zero_lt_one hDreal
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    hpReal0.le hDpos.le (by norm_num)
  norm_num [one_div] at hr
  have hpCubeReal : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hpCubeReal
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The natural ceiling gives the exact-power form without changing the moving
coordinate domain. -/
private theorem lemma144MovingDomainGlobalDepthAt_of_natCeil
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ)
    (hceil : Lemma144MovingDomainNatCeilAt S H C K d Δ N Dmin) :
    Lemma144MovingDomainGlobalDepthAt S H C K d Δ N Dmin := by
  intro D z hDmin hD2 hz2 x hx hxSigma hpower
  have hceilz : ⌈(D : ℝ) ^ (1 / x)⌉₊ = z := by
    rw [hpower]
    exact Nat.ceil_natCast z
  have hc := hceil D hDmin hD2 x hx hxSigma
  rw [hceilz] at hc
  exact hc hz2
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The production Euler product decreases when its cutoff is enlarged. -/
private theorem claim14_5VProduct_le_suzukiVProduct
    (S : BoundingSieve) {z D : ℝ} (hzD : z ≤ D) :
    claim14_5VProduct S D ≤ suzukiVProduct S z := by
  simpa only [claim14_5VProduct, suzukiVProduct] using
    (suzukiVProduct_mono_antitone S hzD)
/-- Concrete normalization from the production Claim-14.5 bound to the
Lemma-14.4 right-hand side.  The only scalar input is the literal inequality
needed after unfolding the already-defined production scale. -/
private theorem ActualClaim145BoundAt.to_lemma144_moving_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ))
    (hscalar : C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤ C)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hsig : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by
    by_cases hodd : N % 2 = 1
    · rw [KappaOneModel.parityDomain, if_pos hodd] at hs
      norm_num at hs
      exact lt_trans zero_lt_one hs
    · rw [KappaOneModel.parityDomain, if_neg hodd] at hs
      exact lt_of_lt_of_le (by norm_num) hs
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hV := claim14_5VProduct_le_suzukiVProduct S hzD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz0 : 0 ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) :=
    (suzukiVProduct_pos S _).le
  have hratio0 : 0 ≤ C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) :=
    div_nonneg hC145 (mul_pos hlog hsig).le
  have hmain := finiteSourceLayer_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2) N hs
  change suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K s at hclaim
  apply hclaim.trans
  unfold claim14_5Scale
  calc
    C145 * (claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ))
        = claim14_5VProduct S (D : ℝ) *
            (C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) *
              Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
                (Real.log (D : ℝ)) ^ (-Δ)) := by ring
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
      gcongr
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 N s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmain) hVz0
/-- The Claim-14.5 scalar is uniformly bounded on the full source range
`D ≥ 2`; no eventual-`D` threshold is used. -/
private theorem claim145_uniform_scalar_normalization
    (C145 d : ℝ) (hC145 : 0 ≤ C145) (hd : 0 < d) :
    0 ≤ claim145UniformNormalizationConstant C145 d ∧
      ∀ D : ℕ, 2 ≤ D →
        C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
          claim145UniformNormalizationConstant C145 d := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hinner2 : 1 < Real.log (27 * (2 : ℝ)) := by
    have harg : 0 < 27 * (2 : ℝ) := by norm_num
    apply (Real.lt_log_iff_exp_lt harg).2
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hsigma2 : 0 < sourceSigma 2 d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hlog2 _) (Real.log_pos hinner2)
  have hden2 : 0 < Real.log 2 * sourceSigma 2 d := mul_pos hlog2 hsigma2
  constructor
  · exact div_nonneg hC145 hden2.le
  intro D hD
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : 0 < (D : ℝ) := by positivity
  have hlogD : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlog_mono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hDpos hDreal
  have hrpow_mono :
      (Real.log (2 : ℝ)) ^ (1 / d) ≤
        (Real.log (D : ℝ)) ^ (1 / d) :=
    Real.rpow_le_rpow hlog2.le hlog_mono (by positivity)
  have h27mono : (27 : ℝ) * 2 ≤ 27 * (D : ℝ) := by nlinarith
  have hlog27Dpos : 0 < Real.log (27 * (D : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog27mono :
      Real.log (27 * (2 : ℝ)) ≤ Real.log (27 * (D : ℝ)) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < 27 * (2 : ℝ) by norm_num)
      (show 0 < 27 * (D : ℝ) by positivity) h27mono
  have hloglog_mono :
      Real.log (Real.log (27 * (2 : ℝ))) ≤
        Real.log (Real.log (27 * (D : ℝ))) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < Real.log (27 * (2 : ℝ)) by linarith [hinner2])
      hlog27Dpos hlog27mono
  have hsigma_mono : sourceSigma 2 d ≤ sourceSigma (D : ℝ) d := by
    unfold sourceSigma
    exact mul_le_mul hrpow_mono hloglog_mono
      (Real.log_pos hinner2).le (Real.rpow_nonneg hlogD.le _)
  have hden_mono :
      Real.log 2 * sourceSigma 2 d ≤
        Real.log (D : ℝ) * sourceSigma (D : ℝ) d :=
    mul_le_mul hlog_mono hsigma_mono hsigma2.le hlogD.le
  exact div_le_div_of_nonneg_left hC145 hden2 hden_mono
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
private theorem lemma144BaseOneUniformConstant_le_global
    {K Δ : ℝ} (hK : 0 ≤ K) :
    lemma144BaseOneUniformConstant K Δ ≤ lemma144BaseOneGlobalConstant Δ := by
  have hsqrt : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsquare : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK
  have hseries := Real.pow_div_factorial_le_exp (Real.sqrt K) hsqrt 2
  norm_num [Nat.factorial] at hseries
  rw [hsquare] at hseries
  have hexp : 0 < Real.exp (Real.sqrt K) := Real.exp_pos _
  have hratio : K / Real.exp (Real.sqrt K) ≤ 2 := by
    apply (div_le_iff₀ hexp).2
    linarith
  have hpow : 0 ≤ (Real.log 2) ^ (Δ - 1) := Real.rpow_nonneg (Real.log_pos (by norm_num)).le _
  unfold lemma144BaseOneUniformConstant lemma144BaseOneGlobalConstant
  calc
    9 * K * (Real.log 2) ^ (Δ - 1) / Real.exp (Real.sqrt K) =
        9 * (Real.log 2) ^ (Δ - 1) * (K / Real.exp (Real.sqrt K)) := by ring
    _ ≤ 9 * (Real.log 2) ^ (Δ - 1) * 2 := by gcongr
    _ = 18 * (Real.log 2) ^ (Δ - 1) := by ring
private theorem baseOne_localError_le_uniformEnvelope
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D : ℕ} {d Δ C K s : ℝ}
    (hD : 2 ≤ D) (hΔ1 : Δ < 1) (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
    (hK : 2 ≤ K) (hs : 1 < s) (hs3 : s ≤ 3) :
    9 * K / (s * Real.log (D : ℝ)) ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
        (Real.log (D : ℝ)) ^ (-Δ) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogmono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show (0 : ℝ) < 2 by norm_num) (zero_lt_one.trans hD1)
      (by exact_mod_cast hD)
  have hexp0 : 0 < Real.exp (Real.sqrt K) := Real.exp_pos _
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hpow :
      (Real.log (D : ℝ)) ^ (Δ - 1) ≤ (Real.log 2) ^ (Δ - 1) :=
    Real.rpow_le_rpow_of_nonpos hlog2 hlogmono (by linarith)
  have hcoef0 :
      9 * K * (Real.log 2) ^ (Δ - 1) ≤
        C * Real.exp (Real.sqrt K) := by
    have hm := mul_le_mul_of_nonneg_right hC hexp0.le
    simpa [lemma144BaseOneUniformConstant, div_eq_mul_inv] using hm
  have hcoef :
      9 * K * (Real.log (D : ℝ)) ^ (Δ - 1) ≤
        C * Real.exp (Real.sqrt K) := by
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hK0)).trans hcoef0
  have hraw :
      9 * K / (s * Real.log (D : ℝ)) ≤
        C * Real.exp (Real.sqrt K) * (1 / s) *
          (Real.log (D : ℝ)) ^ (-Δ) := by
    rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hs) hlog)]
    have hp := mul_le_mul_of_nonneg_right hcoef
      (Real.rpow_nonneg hlog.le (1 - Δ))
    have hpowcancel :
        (Real.log (D : ℝ)) ^ (Δ - 1) *
          (Real.log (D : ℝ)) ^ (1 - Δ) = 1 := by
      rw [← Real.rpow_add hlog]
      norm_num
    calc
      9 * K ≤
          (9 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) *
            (Real.log (D : ℝ)) ^ (1 - Δ) := by
              rw [mul_assoc, hpowcancel, mul_one]
      _ ≤ (C * Real.exp (Real.sqrt K)) *
            (Real.log (D : ℝ)) ^ (1 - Δ) := hp
      _ = (C * Real.exp (Real.sqrt K) * (1 / s) *
            (Real.log (D : ℝ)) ^ (-Δ)) *
              (s * Real.log (D : ℝ)) := by
            rw [show (1 - Δ : ℝ) = -Δ + 1 by ring, Real.rpow_add hlog,
              Real.rpow_one]
            field_simp [ne_of_gt (zero_lt_one.trans hs)]
  have hE : 1 / s ≤ errorEnvelope H 1 (D : ℝ) d s :=
    one_div_le_errorEnvelope_one_lowStrip hH hD1 (zero_lt_one.trans hs) hs3
  have hC0 : 0 ≤ C := by
    have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
      unfold lemma144BaseOneUniformConstant
      positivity
    exact hconst0.trans hC
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg hC0 hexp0.le))
    (Real.rpow_nonneg hlog.le _))
private theorem baseOne_lowStrip_le_uniformEnvelope
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (D : ℕ) (s : ℝ) (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 1) (hs3 : s ≤ 3)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 1 s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hs1 : 1 < s := by
    norm_num [KappaOneModel.parityDomain] at hs ⊢
    exact hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  by_cases hroot : 2 ≤ (D : ℝ) ^ (1 / s)
  · have hdom : s ∈ suzukiParityDomainOne 2 1 := by
      simpa [suzukiParityDomainOne] using hs
    have hbase := lemma14_4_base_one_natCeil
      (S := S) (D := D) (z := ⌈(D : ℝ) ^ (1 / s)⌉₊)
      (s := s) (K := K) rfl hD1 hdom hs3 hroot
      (le_trans (by norm_num) hK) hlocal
    have habs := baseOne_localError_le_uniformEnvelope
      (d := d) hH hD hΔ1 hC hK hs1 hs3
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) habs) (suzukiVProduct_nonneg S _))
  · have hrootlt : (D : ℝ) ^ (1 / s) < 2 := lt_of_not_ge hroot
    have hzle : ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ 2 := Nat.ceil_le.mpr hrootlt.le
    have hzEq : ⌈(D : ℝ) ^ (1 / s)⌉₊ = 2 := by omega
    rw [suzukiActualT_one]
    rw [suzukiSourceV_one_eq_zero_of_cube_lt_below S (by
      intro p hp
      rw [hzEq] at hp
      interval_cases p <;> norm_num <;> omega)]
    apply mul_nonneg (suzukiVProduct_nonneg S _)
    have hmain : 0 ≤ finiteSourceLayer 1 2 1 s := by
      rw [finiteSourceLayer_one_eq_lowStrip hs3]
      positivity
    have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
      errorEnvelope_nonneg H 1 hD1 hs0.le
        (hH.positive _ s hs0).le
    have hC0 : 0 ≤ C := by
      have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
        unfold lemma144BaseOneUniformConstant
        positivity
      exact hconst0.trans hC
    exact add_nonneg hmain (by positivity)
/-- The complete depth-one estimate on the source low strip `1 < s ≤ 3`,
for all `D ≥ 2`, with a constant independent of `K`. -/
private theorem lemma14_4_base_one_lowStrip_global_allD
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hC : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 1 → s ≤ 3 →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 1 s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
  intro D s hD hs hs3 hz2
  exact baseOne_lowStrip_le_uniformEnvelope hH hΔ1
    ((lemma144BaseOneUniformConstant_le_global (by linarith : 0 ≤ K)).trans hC)
    hK hlocal D s hD hs hs3 hz2
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- On the production parity domain the natural power ceiling never exceeds
`D`.  This is the endpoint-order premise of the actual Claim-14.5 bridge. -/
private theorem natCeil_rpow_le_self_on_parityDomain
    {N D : ℕ} {s : ℝ} (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 N) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hs1 : 1 < s := by
    by_cases hodd : N % 2 = 1
    · simp [KappaOneModel.parityDomain, hodd] at hs
      norm_num at hs ⊢
      exact hs
    · have hs2 : 2 ≤ s := by
        simpa [KappaOneModel.parityDomain, hodd] using hs
      linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  apply Nat.ceil_le.mpr
  calc
    (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one hs0).2 hs1.le)
    _ = (D : ℝ) := Real.rpow_one _
/-- The actual Claim-14.5 regime gives the moving Lemma-14.4 target at any
positive common constant dominating the explicit normalization constant. -/
private theorem actualClaim145_to_moving_at_common_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply ActualClaim145BoundAt.to_lemma144_moving_of_scalar S H hC145 hH hD hs
    (by exact_mod_cast natCeil_rpow_le_self_on_parityDomain hD hs)
  · exact (claim145_uniform_scalar_normalization C145 d hC145 hd).2 D hD |>.trans hCnorm
  · exact hclaim
/-- Narrow successor bridge for the forthcoming `K`-uniform Case-I/II
producers.  Its assumptions are their literal production output types at the
single point `(N+1,D,s)`; the predecessor is the actual moving exact-power
contract at cutoff `2`. -/
private theorem lemma14_4_noDmin_successor_of_actual_cases
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ} (N : ℕ)
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (_hK : 2 ≤ K) (_hlocal : HasDimensionOneLocalProductBound S K)
    (hpred : Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (hclaim : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H (N + 1) D d Δ K s C145)
    (hcaseI : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ¬ (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ¬ Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)))
    (hcaseII : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2 := by
  have hpredGlobal := lemma144MovingDomainGlobalDepthAt_of_natCeil
    S H C K d Δ N 2 hpred
  intro D _hcut hD s hs hsSigma hz
  by_cases hs2 : 2 ≤ s
  · by_cases hregime :
        Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s
    · exact actualClaim145_to_moving_at_common_constant S H hC145 hd hCnorm hH hD hs
        (hclaim D s hD hs2 hregime)
    · by_cases hII : Lemma144CaseIIFinalSide (N + 1) s
      · exact hcaseII D s hD hs hsSigma hz hII hpredGlobal
      · exact hcaseI D s hD hs hsSigma hz hregime hII hpredGlobal
  · have hodd : Odd (N + 1) := by
      by_contra heven
      have hmod : (N + 1) % 2 ≠ 1 := by simpa [Nat.odd_iff] using heven
      have : 2 ≤ s := by simpa [KappaOneModel.parityDomain, hmod] using hs
      exact hs2 this
    have hII : Lemma144CaseIIFinalSide (N + 1) s :=
      ⟨hodd, le_trans (le_of_not_ge hs2) (by norm_num)⟩
    exact hcaseII D s hD hs hsSigma hz hII hpredGlobal
/-- Pure all-depth induction glue.  There is no depth bound and no cutoff in the
conclusion.  The successor argument is intended to be instantiated by the
preceding actual Case-I/II bridge once their `K`-uniform producers land. -/
private theorem lemma14_4_noDmin_allDepth_induction
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ)
    (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
    (hsucc : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 →
      Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hbase
  | succ N hN ih => exact hsucc N hN ih
/-- All-depth no-`Dmin` assembler with the real Claim-14.5 and moving-domain
types exposed at the headline.  The only unfilled inputs are the forthcoming
pointwise outputs of the `K`-uniform Case-I and Case-II producers; they are not
collapsed into an abstract complement predicate. -/
private theorem lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
    (hclaim : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145)
    (hcaseI : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ¬ (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ¬ Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)))
    (hcaseII : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  apply lemma14_4_noDmin_allDepth_induction S H C K d Δ hbase
  intro N hN hpred
  exact lemma14_4_noDmin_successor_of_actual_cases S H N hC145 hd hCnorm
    hH hK hlocal hpred
    (fun D s hD hs hregime => hclaim (N + 1) D s (by omega) hD hs hregime)
    (fun D s hD hs hsSigma hz hregime hside hglobal =>
      hcaseI N D s hN hD hs hsSigma hz hregime hside hglobal)
    (fun D s hD hs hsSigma hz hside hglobal =>
      hcaseII N D s hN hD hs hsSigma hz hside hglobal)
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- The literal no-cutoff depth-one base.  The low strip is supplied by
`lemma14_4_base_one_lowStrip_global_allD`; on the complementary Case-I strip
`3 < s`, both the discrete depth-one source and its continuous main term vanish. -/
private theorem lemma14_4_base_one_full_global_allD
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2 := by
  intro D _hcut hD s hs hsSigma hz2
  by_cases hs3 : s ≤ 3
  · exact lemma14_4_base_one_lowStrip_global_allD hH hΔ1 hCbase hK hlocal
      D s hD hs hs3 hz2
  · have hs3' : 3 < s := lt_of_not_ge hs3
    rw [suzukiActualT_one_natCeil_eq_zero_of_three_lt S (by omega) hs3']
    rw [finiteSourceLayer_one_eq_zero_of_three_le hs3'.le, zero_add]
    have hs1 : 1 < s := by
      norm_num [KappaOneModel.parityDomain] at hs ⊢
      exact hs
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
      errorEnvelope_nonneg H 1 hD1 (by linarith) (hH.positive _ s (by linarith)).le
    have hC0 : 0 ≤ C :=
      (by unfold lemma144BaseOneGlobalConstant; positivity :
        0 ≤ lemma144BaseOneGlobalConstant Δ) |>.trans hCbase
    exact mul_nonneg (suzukiVProduct_nonneg S _) (by positivity)
/-- Convert the additive output exported by the strict/even Case-I producers to
exactly the bracketed moving-domain target used by the no-`Dmin` induction. -/
private theorem lemma144_caseI_additive_to_moving
    (S : BoundingSieve) (H : Section13HatLayers)
    {C K d Δ s : ℝ} {M D : ℕ}
    (h : suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
        sigma12InheritedBudget S H M D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply h.trans_eq
  unfold sigma12InheritedBudget
  ring
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hΔ1 : Δ < 1)
    (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hclaim : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145)
    (hstrict : ∀ (M D : ℕ) (s : ℝ),
      2 ≤ M → s ∈ KappaOneModel.parityDomain 2 M →
      s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
      2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
      C1 * K ^ Θ < Real.log (D : ℝ) →
      s ≤ sourceSigma (D : ℝ) d →
      H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
      suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
    (heven : ∀ (M D : ℕ),
      Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
      C1 * K ^ Θ < Real.log (D : ℝ) →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
      suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
        suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
          finiteSourceLayer 1 2 M 2 +
        sigma12InheritedBudget S H M D
          ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2)
    (hcaseII : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  apply lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases S H
    hC145 hd hCnorm hH hK hlocal
    (lemma14_4_base_one_full_global_allD hH.toSection13HatContract hΔ1 hCbase hK hlocal)
    hclaim
  · intro N D s hN hD hs hsSigma hz hregime hnotII hglobal
    have hlarge : C1 * K ^ Θ < Real.log (D : ℝ) :=
      lt_of_not_ge (fun hsmall => hregime (Or.inl hsmall))
    let M := N + 1
    have hM2 : 2 ≤ M := by dsimp [M]; omega
    by_cases hMeven : Even M
    · by_cases hsEq : s = 2
      · subst s
        exact lemma144_caseI_additive_to_moving S H
          (heven M D hMeven hM2 hsSigma hlarge (by simpa [M] using hglobal))
      · have hs2lt : (2 : ℝ) < s := lt_of_le_of_ne (by
          simpa [M, KappaOneModel.parityDomain, Nat.even_iff.mp hMeven] using hs) (Ne.symm hsEq)
        have hpredMod : (M - 1) % 2 = 1 := by
          have hm := Nat.even_iff.mp hMeven
          omega
        have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
          simp [KappaOneModel.parityDomain, hpredMod]
          linarith
        have hnotOdd : ¬ Odd M := Nat.not_odd_iff_even.mpr hMeven
        have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
          simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
          exact hs2lt.le
        have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
          rw [hH.betaHat_eq]
          simpa [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon] using hs2lt
        exact lemma144_caseI_additive_to_moving S H
          (hstrict M D s hM2 (by simpa [M] using hs) hspred hs2lt.le hlower
            hlarge hsSigma hthreshold (by simpa [M] using hglobal))
    · have hModd : Odd M := Nat.not_even_iff_odd.mp hMeven
      have hs3 : (3 : ℝ) < s := by
        apply lt_of_not_ge
        intro hsle
        exact hnotII ⟨by simpa [M] using hModd, hsle⟩
      have hpredMod : (M - 1) % 2 = 0 := by
        have hm := Nat.odd_iff.mp hModd
        omega
      have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
        simp [KappaOneModel.parityDomain, hpredMod]
        linarith
      have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
        rw [ErrorSign.ofDepth_of_odd hModd]
        norm_num [ErrorSign.epsilon]
        exact hs3.le
      have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
        rw [hH.betaHat_eq, ErrorSign.ofDepth_of_odd hModd]
        norm_num [ErrorSign.epsilon]
        exact hs3
      exact lemma144_caseI_additive_to_moving S H
        (hstrict M D s hM2 (by simpa [M] using hs) hspred (by linarith) hlower
          hlarge hsSigma hthreshold (by simpa [M] using hglobal))
  · exact hcaseII
