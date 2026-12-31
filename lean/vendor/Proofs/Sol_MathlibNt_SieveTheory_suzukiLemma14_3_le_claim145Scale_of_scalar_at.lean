/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.suzukiLemma14_3_le_claim145Scale_of_scalar_at`, Prove2Me theorem 2f098f1f-9185-55d2-b09e-6333f29c51ad
  https://prove2.me/theorems/2f098f1f-9185-55d2-b09e-6333f29c51ad
Submission d3c89ff0-f618-4998-bfde-4c157051446a by bm,
  submitted 2026-12-23 07:37 UTC, accepted 2026-12-23 07:38 UTC.
Statement by bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiLemma14_3_le_claim145Scale_of_scalar_at`;
  37 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma141ElementaryMass
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma141LocalProductMass
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma143FullTail
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma143UniformTailCore
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiNatCeilPowerCarrier
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition13_33aebe9a8060
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiVnSemanticResolution
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_UpperRosserDensity
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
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

section
open scoped BigOperators
namespace MathlibNt.SieveTheory
/-- Suzuki's Lemma 14.2: bounds for the infinite exponential tail. -/
private theorem suzuki_lemma14_2_infinite_tail
    (x : ℝ) (M : ℕ) (hx : 0 ≤ x) :
    x ^ M / M.factorial ≤
        (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ∧
      (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ≤
        x ^ M / M.factorial * Real.exp x := by
  let term : ℕ → ℝ := fun n => x ^ n / n.factorial
  let s : Set ℕ := {n | M ≤ n}
  let e : ℕ ≃ s :=
    { toFun := fun k => ⟨M + k, Nat.le_add_right M k⟩
      invFun := fun n => n.1 - M
      left_inv := by
        intro k
        simp
      right_inv := by
        intro n
        apply Subtype.ext
        exact Nat.add_sub_of_le n.2 }
  have htail :
      (∑' n : ℕ, if M ≤ n then term n else 0) =
        ∑' k : ℕ, term (M + k) := by
    calc
      (∑' n : ℕ, if M ≤ n then term n else 0) =
          ∑' n : ℕ, s.indicator term n := by
            congr 1
            funext n
            classical
            by_cases h : M ≤ n <;> simp [s, h]
      _ = ∑' n : s, term n := (tsum_subtype s term).symm
      _ = ∑' k : ℕ, term (e k) :=
        (e.tsum_eq (fun n : s => term n.1)).symm
      _ = ∑' k : ℕ, term (M + k) := by
        congr 1
  have hterm : Summable term := Real.summable_pow_div_factorial x
  have hshift : Summable (fun k : ℕ => term (M + k)) :=
    hterm.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hfactorial (k : ℕ) :
      (M.factorial : ℝ) * k.factorial ≤ (M + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (M + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add M k)
  have hpoint (k : ℕ) :
      term (M + k) ≤ (x ^ M / M.factorial) * (x ^ k / k.factorial) := by
    change x ^ (M + k) / (M + k).factorial ≤
      (x ^ M / M.factorial) * (x ^ k / k.factorial)
    rw [pow_add, div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (M + k).factorial)
      (by positivity : (0 : ℝ) < M.factorial * k.factorial)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hfactorial k)
        (mul_nonneg (pow_nonneg hx M) (pow_nonneg hx k))
  have hexp : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp x)
  have hscaled :
      HasSum (fun k : ℕ => (x ^ M / M.factorial) * (x ^ k / k.factorial))
        (x ^ M / M.factorial * Real.exp x) :=
    hexp.mul_left (x ^ M / M.factorial)
  constructor
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    simpa [term] using
      hshift.le_tsum 0 (fun k hk => by positivity)
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    calc
      (∑' k : ℕ, term (M + k)) ≤
          ∑' k : ℕ, (x ^ M / M.factorial) * (x ^ k / k.factorial) :=
        hshift.tsum_le_tsum hpoint hscaled.summable
      _ = x ^ M / M.factorial * Real.exp x := hscaled.tsum_eq
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Real Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
/-- Lemma 14.1's total-mass estimate, obtained only from the dimension-one
local Euler-product bound. -/
private theorem lemmaFourteenOne_localProduct_mass
    {S : BoundingSieve} {K z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hz : 2 ≤ z) :
    suzukiPrimeMassBelow S z ≤
      Real.log (Real.log z / Real.log 2) +
        Real.log (1 + K / Real.log 2) := by
  classical
  let A := S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
  have hprime (p : ℕ) (hp : p ∈ A) : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdiv (p : ℕ) (hp : p ∈ A) : p ∣ S.prodPrimes := by
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  have hnu_pos (p : ℕ) (hp : p ∈ A) : 0 < S.nu p :=
    S.nu_pos_of_prime p (hprime p hp) (hdiv p hp)
  have hone_sub_pos (p : ℕ) (hp : p ∈ A) : 0 < 1 - S.nu p :=
    sub_pos.mpr (S.nu_lt_one_of_prime p (hprime p hp) (hdiv p hp))
  have hterm (p : ℕ) (hp : p ∈ A) :
      S.nu p ≤ -Real.log (1 - S.nu p) := by
    have hlog := Real.log_le_sub_one_of_pos (hone_sub_pos p hp)
    linarith
  have hmass_log :
      (∑ p ∈ A, S.nu p) ≤
        Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
    calc
      (∑ p ∈ A, S.nu p) ≤ ∑ p ∈ A, -Real.log (1 - S.nu p) := by
        exact Finset.sum_le_sum fun p hp => hterm p hp
      _ = ∑ p ∈ A, Real.log ((1 - S.nu p)⁻¹) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Real.log_inv]
      _ = Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
        rw [Real.log_prod]
        intro p hp
        exact inv_ne_zero (ne_of_gt (hone_sub_pos p hp))
  have hA :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z) = A := by
    ext p
    simp only [A, Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · rintro ⟨hpS, hpz⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      exact ⟨hpS, (by exact_mod_cast hpprime.two_le), hpz⟩
  have hprod_le :
      (∏ p ∈ A, (1 - S.nu p)⁻¹) ≤
        Real.log z / Real.log 2 * (1 + K / Real.log 2) := by
    have h := hlocal 2 z (by norm_num) hz
    simpa only [hA] using h
  have hprod_pos : 0 < ∏ p ∈ A, (1 - S.nu p)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (hone_sub_pos p hp)
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  have hlog_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_z_pos : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz)
  have hfirst_pos : 0 < Real.log z / Real.log 2 := div_pos hlog_z_pos hlog_two_pos
  have hbound_pos :
      0 < Real.log z / Real.log 2 * (1 + K / Real.log 2) :=
    hprod_pos.trans_le hprod_le
  have hsecond_pos : 0 < 1 + K / Real.log 2 :=
    by nlinarith
  unfold suzukiPrimeMassBelow
  change (∑ p ∈ A, S.nu p) ≤ _
  calc
    (∑ p ∈ A, S.nu p) ≤ Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := hmass_log
    _ ≤ Real.log (Real.log z / Real.log 2 * (1 + K / Real.log 2)) := hlog_le
    _ = Real.log (Real.log z / Real.log 2) + Real.log (1 + K / Real.log 2) := by
      rw [Real.log_mul (ne_of_gt hfirst_pos) (ne_of_gt hsecond_pos)]
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
/-- The elementary symmetric sum of fixed degree is bounded by the corresponding
power sum, with the factorial accounting for all orderings of each subset. -/
private theorem factorial_mul_sum_powersetCard_prod_le_pow_sum
    {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (ell : ℕ) :
    (ell.factorial : ℝ) * (∑ u ∈ P.powersetCard ell, ∏ p ∈ u, w p) ≤
     (∑ p ∈ P, w p) ^ ell := by
  induction P using Finset.induction generalizing ell with
  | empty =>
     cases ell with
     | zero => simp
     | succ n => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert a P ha ih =>
     have hwa : 0 ≤ w a := hw a (by simp)
     have hwP : ∀ p ∈ P, 0 ≤ w p := fun p hp => hw p (by simp [hp])
     cases ell with
     | zero => simp
     | succ n =>
         rw [Finset.powersetCard_succ_insert ha]
         have hdisj : Disjoint (P.powersetCard n.succ)
             ((P.powersetCard n).image (insert a)) := by
           rw [Finset.disjoint_left]
           intro u hu hu'
           obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu'
           have hva : a ∈ insert a v := Finset.mem_insert_self a v
           exact ha ((Finset.mem_powersetCard.mp hu).1 hva)
         rw [Finset.sum_union hdisj]
         have himage :
             ∑ u ∈ (P.powersetCard n).image (insert a), ∏ p ∈ u, w p =
               w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p := by
           rw [Finset.sum_image]
           · rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro u hu
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             rw [Finset.prod_insert hau]
           · intro u hu v hv huv
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             have hav : a ∉ v :=
               fun hav => ha ((Finset.mem_powersetCard.mp hv).1 hav)
             have h := congrArg (fun t => t.erase a) huv
             simpa [hau, hav] using h
         rw [himage]
         have ih_succ := ih hwP n.succ
         have ih_n := ih hwP n
         have hsum_nonneg : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hwP
         calc
           (n.succ.factorial : ℝ) *
               ((∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p)
               = (n.succ.factorial : ℝ) *
                   (∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 (n.succ : ℝ) * w a *
                   ((n.factorial : ℝ) *
                     ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p) := by
                   rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
                   ring
           _ ≤ (∑ p ∈ P, w p) ^ n.succ +
                 (n.succ : ℝ) * w a * (∑ p ∈ P, w p) ^ n :=
                   add_le_add ih_succ
                     (mul_le_mul_of_nonneg_left ih_n
                       (mul_nonneg (Nat.cast_nonneg _) hwa))
           _ ≤ ((∑ p ∈ P, w p) + w a) ^ n.succ := by
                   have hpow := pow_add_mul_le_add_pow hsum_nonneg
                     (add_nonneg (mul_nonneg (by norm_num) hsum_nonneg) hwa) n.succ
                   rw [Nat.succ_sub_one] at hpow
                   simpa [mul_assoc, mul_left_comm, mul_comm] using hpow
           _ = (∑ p ∈ insert a P, w p) ^ n.succ := by
                   rw [Finset.sum_insert ha, add_comm]
end MathlibNt.SieveTheory.LinearSieve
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
private theorem nu_nonneg_of_mem_primeFactors (S : BoundingSieve) {p : ℕ}
    (hp : p ∈ S.prodPrimes.primeFactors) : 0 ≤ S.nu p := by
  exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.1).le
private theorem elementaryMass_recurrence (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S (n + 1) z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiElementaryMass S n p := by
  induction z with
  | zero =>
      unfold suzukiElementaryMass
      have hs : suzukiSupportedBelow S 0 = ∅ := by
        ext p
        simp [suzukiSupportedBelow]
      rw [hs, powersetCard_eq_empty.mpr (by simp)]
      simp
  | succ z ih =>
      by_cases hz : z ∈ S.prodPrimes.primeFactors
      · have hs : suzukiSupportedBelow S (z + 1) =
            insert z (suzukiSupportedBelow S z) := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter, mem_insert]
          constructor
          · rintro ⟨hpP, hpz⟩
            rcases Nat.lt_succ_iff.mp hpz with hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hpP, hlt⟩
          · rintro (rfl | ⟨hpP, hpz⟩)
            · exact ⟨hz, Nat.lt_succ_self _⟩
            · exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        have hnot : z ∉ suzukiSupportedBelow S z := by
          simp [suzukiSupportedBelow]
        unfold suzukiElementaryMass at ih
        unfold suzukiElementaryMass
        rw [hs, powersetCard_succ_insert hnot n]
        rw [sum_union]
        · rw [sum_insert hnot, ih]
          rw [sum_image]
          · have hsum :
                (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ insert z x, S.nu p) =
                S.nu z * (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ x, S.nu p) := by
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro x hx
              have hzx : z ∉ x := fun hzx =>
                hnot ((mem_powersetCard.mp hx).1 hzx)
              rw [prod_insert hzx]
            rw [hsum]
            ring
          · intro a ha b hb hab
            have hza : z ∉ a := fun hza =>
              hnot ((mem_powersetCard.mp ha).1 hza)
            have hzb : z ∉ b := fun hzb =>
              hnot ((mem_powersetCard.mp hb).1 hzb)
            have h := congrArg (fun t : Finset ℕ => t.erase z) hab
            simpa [hza, hzb] using h
        · rw [disjoint_left]
          intro t htold htnew
          rw [mem_powersetCard] at htold
          rw [mem_image] at htnew
          rcases htnew with ⟨u, hu, rfl⟩
          exact hnot (htold.1 (mem_insert_self z u))
      · have hs : suzukiSupportedBelow S (z + 1) =
            suzukiSupportedBelow S z := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter]
          constructor
          · rintro ⟨hpP, hpz⟩
            have hpne : p ≠ z := fun h => hz (h ▸ hpP)
            exact ⟨hpP, lt_of_le_of_ne (Nat.lt_succ_iff.mp hpz) hpne⟩
          · rintro ⟨hpP, hpz⟩
            exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        unfold suzukiElementaryMass at ih ⊢
        rw [hs]
        exact ih
private theorem elementaryMass_nonneg (S : BoundingSieve) (n z : ℕ) :
    0 ≤ suzukiElementaryMass S n z := by
  unfold suzukiElementaryMass
  apply sum_nonneg
  intro t ht
  apply prod_nonneg
  intro p hp
  have htSub := (mem_powersetCard.mp ht).1 hp
  exact nu_nonneg_of_mem_primeFactors S (mem_filter.mp htSub).1
private theorem sourceDiscreteEuler_le_one (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z ≤ 1 := by
  unfold sourceDiscreteEuler
  apply Finset.prod_le_one
  · intro p hp
    have hpP := (mem_filter.mp hp).1
    have hlt := S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1
    linarith
  · intro p hp
    have hnu := nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1
    linarith
/-- The literal source recursion is bounded by the elementary symmetric mass on
all supported primes below `z`; source cutoffs are only discarded by
nonnegativity. -/
private theorem suzukiSourceV_le_elementaryMass
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤ suzukiElementaryMass S n z := by
  induction n using Nat.twoStepInduction generalizing D z with
  | zero =>
      simp [suzukiSourceV, suzukiElementaryMass]
  | one =>
      rw [suzukiSourceV_one, elementaryMass_recurrence S 0 z]
      have hsub :
          (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) ⊆
            suzukiSupportedBelow S z := filter_subset _ _
      calc
        (∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
            S.nu p * sourceDiscreteEuler S p) ≤
            ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum
                intro p hp
                have hpP := (mem_filter.mp (mem_filter.mp hp).1).1
                have hnu := nu_nonneg_of_mem_primeFactors S hpP
                have he := sourceDiscreteEuler_le_one S p
                simpa [suzukiElementaryMass, suzukiSupportedBelow] using
                  (mul_le_mul_of_nonneg_left he hnu)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (elementaryMass_nonneg S 0 p)
  | more n ih0 ih1 =>
      rw [suzukiSourceV_succ_of_pos S (n := n + 1) (by omega)]
      rw [elementaryMass_recurrence S (n + 1) z]
      have hsub :
          suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors ⊆
            suzukiSupportedBelow S z := by
        intro p hp
        exact (mem_filter.mp hp).1
      calc
        (∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
            S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p) ≤
            ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum
                intro p hp
                exact mul_le_mul_of_nonneg_left (ih1 (D := D ⌈/⌉ p) (z := p))
                  (nu_nonneg_of_mem_primeFactors S (mem_filter.mp (mem_filter.mp hp).1).1)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (elementaryMass_nonneg S (n + 1) p)
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
@[simp] private theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl
/-- The recursive presentation above is exactly Suzuki's displayed finite
parity sum, not an unbounded series or a depth scan. -/
private theorem suzukiActualT_eq_parity_sum (S : BoundingSieve) (N D z : ℕ) :
    suzukiActualT S N D z =
      ∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z := by
  induction N using Nat.twoStepInduction with
  | zero =>
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp [suzukiActualParityCarrier] at hn
      omega
  | one =>
      have hc : suzukiActualParityCarrier 1 = {1} := by
        ext n
        simp [suzukiActualParityCarrier]
        omega
      rw [hc]
      simp [suzukiActualT]
  | more n ih ih1 =>
      rw [suzukiActualT_add_two, ih]
      simp only [suzukiActualParityCarrier, Finset.sum_filter,
        Finset.sum_range_succ]
      have hsame : (n + 2) % 2 = n % 2 := by omega
      have hflip : (n + 1) % 2 ≠ n % 2 := by omega
      simp [hsame, hflip]
      ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
/-- The elementary symmetric mass is bounded by the corresponding power sum,
with the exact factorial denominator. -/
private theorem suzukiElementaryMass_le_pow_div_factorial
    (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S n z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial := by
  have hnu : ∀ p ∈ suzukiSupportedBelow S z, 0 ≤ S.nu p := by
    intro p hp
    have hpP := (mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hmul := LinearSieve.factorial_mul_sum_powersetCard_prod_le_pow_sum
    (suzukiSupportedBelow S z) S.nu hnu n
  have hfac : (0 : ℝ) < n.factorial := by positivity
  unfold suzukiElementaryMass
  apply (le_div_iff₀ hfac).2
  simpa [mul_comm] using hmul
/-- Lemma 14.1 factorial bound, combining source domination by the elementary
symmetric mass with its ordered-tuple/factorial estimate. -/
private theorem suzukiSourceV_le_pow_div_factorial
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial :=
  (suzukiSourceV_le_elementaryMass S n D z).trans
    (suzukiElementaryMass_le_pow_div_factorial S n z)
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory
/-- Abstract finite-to-infinite step in Suzuki Lemma 14.3.  The finite carrier
may depend on `N`; the right side does not. -/
private theorem suzukiActualT_le_exponentialTail_of_support
    (S : BoundingSieve) {N D z M : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hzero : ∀ n : ℕ, n < M → suzukiSourceV S n D z = 0)
    (h141 : SuzukiLemma141Majorant S D z L) :
    suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
  rw [suzukiActualT_eq_parity_sum]
  let f : ℕ → ℝ := fun n =>
    if M ≤ n then L ^ n / (n.factorial : ℝ) else 0
  have hf : Summable f := by
    have hfull : Summable (fun n : ℕ => L ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial L
    have hi := hfull.indicator (Set.Ici M)
    apply hi.congr
    intro n
    by_cases hMn : M ≤ n
    · have hnmem : n ∈ Set.Ici M := hMn
      simp [f, Set.indicator, hnmem, hMn]
    · have hnmem : n ∉ Set.Ici M := by simpa using hMn
      simp [f, Set.indicator, hnmem, hMn]
  calc
    (∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z) =
        ∑ n ∈ suzukiActualParityCarrier N,
          (if M ≤ n then suzukiSourceV S n D z else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hMn : M ≤ n
      · simp [hMn]
      · rw [if_neg hMn, hzero n (Nat.lt_of_not_ge hMn)]
    _ ≤ ∑ n ∈ suzukiActualParityCarrier N, f n := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hMn : M ≤ n
      · simpa [f, hMn] using h141 n
      · simp [f, hMn]
    _ ≤ ∑' n : ℕ, f n := by
      apply hf.sum_le_tsum (suzukiActualParityCarrier N)
      intro n hn
      by_cases hMn : M ≤ n
      · simp only [f, if_pos hMn]
        exact div_nonneg (pow_nonneg hL n) (by positivity)
      · simp [f, hMn]
    _ = suzukiExponentialTail L M := by
      simp only [suzukiExponentialTail, f]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
/-- The elementary lower bound `m! ≥ exp (m log m - m)`.  We retain only the
main two terms of Mathlib's global Stirling lower bound. -/
private theorem exp_nat_mul_log_sub_nat_le_factorial
    (m : ℕ) (hm : 0 < m) :
    Real.exp ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
      (m.factorial : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hpi := Real.two_le_pi
    linarith
  have hmain :
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
        Real.log (m.factorial : ℝ) := by
    calc
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
          (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
            Real.log (m : ℝ) / 2 + Real.log (2 * Real.pi) / 2 := by
        linarith
      _ ≤ Real.log (m.factorial : ℝ) :=
        Stirling.le_log_factorial_stirling (Nat.ne_of_gt hm)
  rw [← Real.exp_log (show (0 : ℝ) < (m.factorial : ℝ) by positivity)]
  exact Real.exp_le_exp.mpr hmain
/-- Exact log-exponent conversion at a positive integer cutoff.  This is the
form to use immediately after obtaining the standard exponential-tail bound
`L^M / M! * exp L`. -/
private theorem pow_div_factorial_mul_exp_le_logExponent
    {L T : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (hT : T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
  have hfac := exp_nat_mul_log_sub_nat_le_factorial M hM
  have hpow0 : 0 ≤ L ^ M := pow_nonneg hL.le M
  have hquot :
      L ^ M / (M.factorial : ℝ) ≤
        L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) :=
    div_le_div_of_nonneg_left hpow0 (Real.exp_pos _) hfac
  have hmul := mul_le_mul_of_nonneg_right hquot (Real.exp_pos L).le
  calc
    T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L := hT
    _ ≤ L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) *
        Real.exp L := hmul
    _ = Real.exp
          (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
      have hpowexp : L ^ M = Real.exp ((M : ℝ) * Real.log L) := by
        calc
          L ^ M = Real.exp (Real.log L) ^ M := by rw [Real.exp_log hL]
          _ = Real.exp ((M : ℝ) * Real.log L) :=
            (Real.exp_nat_mul (Real.log L) M).symm
      rw [hpowexp, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
/-- Floor-error conversion in the exact cutoff used by Suzuki Lemma 14.3.

The explicit condition `exp 1 * L ≤ s - 2` implies both positivity and that
`x ↦ x (1 + log L - log x)` is already decreasing in the only comparison
needed here.  Since

` s - 2 < ⌊s - 2⌋₊ + 1`,

the integer exponent can therefore be replaced by the real endpoint `s - 2`
without any hidden asymptotic predicate or Big-O constant. -/
private theorem floorTail_le_claim145_logExponent
    {s L T : ℝ} (hL : 0 < L)
    (hlarge : Real.exp 1 * L ≤ s - 2)
    (hT : T ≤
      L ^ (⌊s - 2⌋₊ + 1) /
          (((⌊s - 2⌋₊ + 1).factorial : ℕ) : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) := by
  let M : ℕ := ⌊s - 2⌋₊ + 1
  have hM : 0 < M := by simp [M]
  have hbasePos : 0 < Real.exp 1 * L := mul_pos (Real.exp_pos _) hL
  have hx : 0 < s - 2 := hbasePos.trans_le hlarge
  have hfloorNonneg : 0 ≤ s - 2 := hx.le
  have hxM : s - 2 < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (s - 2))
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlogxM : Real.log (s - 2) ≤ Real.log (M : ℝ) := by
    exact (Real.strictMonoOn_log hx hMreal hxM).le
  have hprodPos : 0 < Real.exp 1 * L := hbasePos
  have hlogLarge :
      Real.log (Real.exp 1 * L) ≤ Real.log (s - 2) :=
    Real.strictMonoOn_log.monotoneOn hprodPos hx hlarge
  have hlogProd :
      Real.log (Real.exp 1 * L) = 1 + Real.log L := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hL), Real.log_exp]
  have hcoef : 1 + Real.log L - Real.log (s - 2) ≤ 0 := by
    rw [hlogProd] at hlogLarge
    linarith
  have hMlog :
      (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ)) ≤
        (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hlogxM _) hMreal.le
  have hfloorError :
      (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) ≤
        (s - 2) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonpos_right hxM.le hcoef
  have hexact :
      T ≤ Real.exp
        (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
    apply pow_div_factorial_mul_exp_le_logExponent hL hM
    simpa [M] using hT
  exact hexact.trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (hMlog.trans hfloorError)))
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
/-- Exact carrier transport from an arbitrary positive real cutoff to its
natural ceiling. -/
private theorem suzukiSupportedBelow_natCeil_eq_powerReal
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiSupportedBelow S z = suzukiSupportedBelowPowerReal S x := by
  ext p
  simp only [suzukiSupportedBelow, suzukiSupportedBelowPowerReal, mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]
/-- Carrier transport remains exact after any additional recurrence filter. -/
private theorem suzukiSupportedBelow_filter_natCeil_eq_powerReal
    (S : BoundingSieve) (P : ℕ → Prop) [DecidablePred P]
    {x : ℝ} {z : ℕ} (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter P =
      (suzukiSupportedBelowPowerReal S x).filter P := by
  rw [suzukiSupportedBelow_natCeil_eq_powerReal S hx hz]
/-- In particular, the terminal filter in the base source layer is unchanged. -/
private theorem suzukiSourceBaseCarrier_natCeil_eq_powerReal
    (S : BoundingSieve) (D : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) =
      (suzukiSupportedBelowPowerReal S x).filter (fun p => D ≤ p ^ 3) := by
  exact suzukiSupportedBelow_filter_natCeil_eq_powerReal S _ hx hz
/-- The complete source-recurrence outer carrier is unchanged by replacing a
positive real cutoff by its natural ceiling. -/
private theorem suzukiSourceOuterCarrier_natCeil_eq_powerReal
    (n D : ℕ) (P : Finset ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceOuterCarrier n D z P =
      suzukiSourceOuterCarrierPowerReal n D x P := by
  ext p
  simp only [suzukiSourceOuterCarrier, suzukiSourceOuterCarrierPowerReal,
    mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]
/-- Exact successor recurrence with an arbitrary positive real power cutoff. -/
private theorem suzukiSourceV_succ_natCeil_eq_powerReal
    (S : BoundingSieve) {n D z : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D x S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  rw [suzukiSourceOuterCarrier_natCeil_eq_powerReal _ _ _ hx hz]
/-- A positive natural base has a positive real `1/s` power cutoff, for every
real power parameter `s`. -/
private theorem natCast_rpow_one_div_pos {D : ℕ} (hD : 0 < D) (s : ℝ) :
    0 < (D : ℝ) ^ (1 / s) := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _
/-- Convenient exact source-successor recurrence specialization to
`D^(1/s)`. -/
private theorem suzukiSourceV_succ_natCeil_rpow_eq
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hn : 0 < n) (hD : 0 < D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D ((D : ℝ) ^ (1 / s)) S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p :=
  suzukiSourceV_succ_natCeil_eq_powerReal S hn
    (natCast_rpow_one_div_pos hD s) hz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
private theorem nat_pow_lt_of_lt_rpow_one_div
    {p D m : ℕ} {s : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hp : (p : ℝ) < (D : ℝ) ^ (1 / s)) (hp1 : 1 ≤ p)
    (hm : (m : ℝ) ≤ s) :
    p ^ m < D := by
  have hbase : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hmono : (p : ℝ) ^ (m : ℝ) ≤ (p : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le hbase hm
  have hstrict :
      (p : ℝ) ^ s < ((D : ℝ) ^ (1 / s)) ^ s :=
    Real.rpow_lt_rpow (by positivity) hp hs
  have hD0 : (0 : ℝ) ≤ D := by positivity
  rw [← Real.rpow_mul hD0] at hstrict
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hone : (1 / s) * s = (1 : ℝ) := by field_simp
  rw [hone, Real.rpow_one] at hstrict
  have hcast : ((p ^ m : ℕ) : ℝ) < (D : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact hmono.trans_lt hstrict
  exact_mod_cast hcast
/-- The lower-cutoff carrier is literally empty at the real power cutoff.
This is the strict-carrier replacement for a ceiling-power inequality. -/
private theorem suzukiSourceLowerCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
        (fun p => D ≤ p ^ (n + 2)) = ∅ := by
  ext p
  constructor
  · intro hp
    simp only [Finset.mem_filter, suzukiSupportedBelowPowerReal] at hp
    rcases hp with ⟨⟨hpP, hplt⟩, hDpow⟩
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpowlt : p ^ (n + 2) < D :=
      nat_pow_lt_of_lt_rpow_one_div hD hs hplt hpPrime.one_le (by
        exact_mod_cast hns)
    omega
  · intro hp
    simp at hp
/-- Consequently the complete source outer carrier is empty.  The proof uses
its exact strict real-cutoff presentation, not finite-support exhaustion. -/
private theorem suzukiSourceOuterCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    suzukiSourceOuterCarrierPowerReal n D ((D : ℝ) ^ (1 / s))
        S.prodPrimes.primeFactors = ∅ := by
  have hempty := suzukiSourceLowerCarrier_rpow_eq_empty S hD hs hns
  ext prime
  constructor
  · intro hp
    have hpLower : prime ∈
        (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
          (fun p => D ≤ p ^ (n + 2)) :=
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    rw [hempty] at hpLower
    exact hpLower
  · intro hp
    simp at hp
/-- Actual source layers through `⌊s-2⌋₊` vanish for the natural-ceiling
choice `z = ⌈D^(1/s)⌉₊`. -/
private theorem suzukiSourceV_eq_zero_below_natCeil_rpow
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hn : n ≤ ⌊s - 2⌋₊) :
    suzukiSourceV S n D z = 0 := by
  have hs0 : 0 < s := by linarith
  have hfloor : (⌊s - 2⌋₊ : ℝ) ≤ s - 2 :=
    Nat.floor_le (sub_nonneg.mpr hs)
  have hns : (n : ℝ) + 2 ≤ s := by
    have hcast : (n : ℝ) ≤ (⌊s - 2⌋₊ : ℕ) := by exact_mod_cast hn
    linarith
  cases n with
  | zero => rfl
  | succ k =>
      cases k with
      | zero =>
          rw [suzukiSourceV_one]
          rw [suzukiSourceBaseCarrier_natCeil_eq_powerReal S D
            (natCast_rpow_one_div_pos (by omega : 0 < D) s) hz]
          have hempty := suzukiSourceLowerCarrier_rpow_eq_empty
            (S := S) (n := 1) hD hs0 (by simpa using hns)
          rw [hempty]
          simp
      | succ k =>
          rw [suzukiSourceV_succ_natCeil_rpow_eq S
            (n := k + 1) (D := D) (z := z) (s := s)
            (by omega) (by omega) hz]
          have hempty := suzukiSourceOuterCarrier_rpow_eq_empty
            (S := S) (n := k + 2) hD hs0 (by
              norm_num at hns ⊢
              linarith)
          rw [hempty]
          simp
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
/-- The natural and real presentations of the supported prime mass agree at a
natural cutoff. -/
private theorem suzukiPrimeMassBelow_natCast (S : BoundingSieve) (z : ℕ) :
    (∑ p ∈ suzukiSupportedBelow S z, S.nu p) =
      suzukiPrimeMassBelow S (z : ℝ) := by
  unfold suzukiSupportedBelow suzukiPrimeMassBelow
  congr 1
  ext p
  simp
/-- Pointwise Lemma 14.1, with its source parameter discharged directly from
Suzuki's dimension-one local-product hypothesis. -/
private theorem suzukiLemma14_1_pointwise_of_localProduct
    (S : BoundingSieve) {K : ℝ} (n D z : ℕ)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hz : 2 ≤ z) :
    suzukiSourceV S n D z ≤
      suzukiSourceL (z : ℝ) K ^ n / (n.factorial : ℝ) := by
  let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hAL : A ≤ suzukiSourceL (z : ℝ) K := by
    dsimp only [A]
    rw [suzukiPrimeMassBelow_natCast S z]
    exact lemmaFourteenOne_localProduct_mass hlocal hzR
  have hpow : A ^ n ≤ suzukiSourceL (z : ℝ) K ^ n := by
    exact pow_le_pow_left₀ hA hAL n
  exact (suzukiSourceV_le_pow_div_factorial S n D z).trans
    (div_le_div_of_nonneg_right hpow (by positivity))
/-- The explicit form of Lemma 14.3 at the natural-ceiling cutoff.  Here
`M = ⌊s - 2⌋₊ + 1`; all former majorant, power, and mass premises have been
eliminated, and the right-hand side is independent of `N`. -/
private theorem suzukiLemma14_3_natCeil_uniform_explicit
    (S : BoundingSieve) {N D z : ℕ} {s K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
          ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
        Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  let M := ⌊s - 2⌋₊ + 1
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpow_gt_one : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    exact Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hzgt : 1 < z := by
    rw [hz, Nat.lt_ceil]
    simpa [one_div] using hpow_gt_one
  have hz2 : 2 ≤ z := by omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal hzR
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      dsimp only [M] at hn
      exact suzukiSourceV_eq_zero_below_natCeil_rpow S hD hs hz (by omega)
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp :
      suzukiExponentialTail L M ≤
        L ^ M / (M.factorial : ℝ) * Real.exp L := by
    exact (suzuki_lemma14_2_infinite_tail L M hL).2
  exact htail.trans hexp
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- For `D ≥ 2` and `s ≥ 2`, the natural ceiling of `D^(1/s)` is still at most
`D`.  Thus the ceiling does not force the Lemma-14.1 logarithmic parameter to be
evaluated beyond `D`. -/
private theorem claim145_natCeil_rpow_le
    {D : ℕ} {s : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ (1 : ℝ) := by
    have : 1 ≤ s := by linarith
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this)
  have hrpow : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDR hexp
  have hrpowD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using hrpow
  exact Nat.ceil_le.mpr hrpowD
/-- Monotonicity of the explicit Lemma-14.1 source parameter on the range where
both inner logarithms are positive. -/
private theorem suzukiSourceL_mono
    {x y K : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    suzukiSourceL x K ≤ suzukiSourceL y K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
  have hquotxy : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 := by
    exact div_le_div_of_nonneg_right hlogxy hlog2.le
  have hquotx : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos hx) hlog2
  have hquoty : 0 < Real.log y / Real.log 2 := hquotx.trans_le hquotxy
  unfold suzukiSourceL
  gcongr
/-- The actual ceiling cutoff has no larger Lemma-14.1 logarithmic parameter
than the unrounded ambient cutoff `D`.  This is the ceiling-sensitive estimate
needed before any asymptotic comparison. -/
private theorem suzukiSourceL_natCeil_rpow_le
    {D : ℕ} {s K : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    suzukiSourceL (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) K ≤
      suzukiSourceL (D : ℝ) K := by
  have hpow : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    exact Real.one_lt_rpow hD1 (one_div_pos.mpr (by linarith))
  have hz1 : (1 : ℝ) < (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℕ) := by
    have hpow' : ((1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / s) := by simpa using hpow
    exact_mod_cast ((Nat.lt_ceil).mpr hpow' : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊)
  apply suzukiSourceL_mono hz1
  exact_mod_cast claim145_natCeil_rpow_le hD hs
/-- The Proposition-13.1(ii) lower profile gives a literal lower bound for the
Claim-14.5 scale.  This step is uniform in the parity/depth `N`; the only use of
`N` is to select one of the two signs covered by the source theorem. -/
private theorem claim14_5Scale_lower_of_proposition131ii
    (S : BoundingSieve) (H : Section13HatLayers)
    {N : ℕ} {D d Δ σ K C M s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hM : M ≤ s)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t) :
    claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) ≤
      claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 0 < 1 + s ^ d / Real.log D := by
    have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs.le _
    have : 0 ≤ s ^ d / Real.log D := div_nonneg hpow hlogD.le
    linarith
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
  have hfront : 0 ≤
      claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * σ)) := by
    positivity
  have htail : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hpowbase : 0 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.rpow_nonneg hbase.le _
  have hT := hprop (ErrorSign.ofDepth N) s hM
  unfold claim14_5Scale errorEnvelope
  norm_num [Section13HatLayers.kappaHat, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hpowbase hs.le)) hfront)
    htail
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators
open Finset
open MathlibNt
open MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_suzukiLemma14_3_le_claim145Scale_of_scalar_at
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ σ K C M C145 s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hσ : 0 < σ) (hs : 2 ≤ s) (hM : M ≤ s)
    (hKpos : 0 < K) (hC145 : 0 ≤ C145)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t)
    (hsourceLarge : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2)
    (hscalar :
      Real.exp
          (suzukiSourceL (D : ℝ) K +
            (s - 2) *
              (1 + Real.log (suzukiSourceL (D : ℝ) K) - Real.log (s - 2))) ≤
        C145 *
          (claim14_5VProduct S (D : ℝ) *
            (Real.exp (Real.sqrt K) / (Real.log (D : ℝ) * σ)) *
            ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
              proposition131iiLowerProfile C s) *
            (Real.log (D : ℝ)) ^ (-Δ))) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ σ K s := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let LD : ℝ := suzukiSourceL (D : ℝ) K
  let Lz : ℝ := suzukiSourceL (z : ℝ) K
  have hD1 : 1 < D := by omega
  have hLzle : Lz ≤ LD := by
    simpa [z, Lz, LD] using
      suzukiSourceL_natCeil_rpow_le (D := D) (s := s) (K := K) hD hs
  have hLz0 : 0 < Lz := by
    have hz2 : 2 ≤ z := by
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast hD1)
          (one_div_pos.mpr (by linarith))
      have hz1nat : 1 < z := by
        dsimp [z]
        apply (Nat.lt_ceil).mpr
        simpa using hp
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : Real.log 2 ≤ Real.log (z : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (z : ℝ) by positivity) (by exact_mod_cast hz2)
    have hfirst : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ hlog2).2 (by simpa using hlogz)
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hKpos hlog2
      linarith
    dsimp [Lz, suzukiSourceL]
    linarith
  have hlargeZ : Real.exp 1 * Lz ≤ s - 2 :=
    (mul_le_mul_of_nonneg_left hLzle (Real.exp_pos 1).le).trans hsourceLarge
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := K)
    hlocal hD1 hs rfl
  have hlog := floorTail_le_claim145_logExponent hLz0 hlargeZ htail
  have hlogmono :
      Real.exp
          (Lz + (s - 2) * (1 + Real.log Lz - Real.log (s - 2))) ≤
        Real.exp
          (LD + (s - 2) * (1 + Real.log LD - Real.log (s - 2))) := by
    apply Real.exp_le_exp.mpr
    have hLD0 : 0 < LD := hLz0.trans_le hLzle
    have hlogs : Real.log Lz ≤ Real.log LD :=
      Real.strictMonoOn_log.monotoneOn hLz0 hLD0 hLzle
    have hsnonneg : 0 ≤ s - 2 := sub_nonneg.mpr hs
    nlinarith [mul_le_mul_of_nonneg_left hlogs hsnonneg]
  have hlower := claim14_5Scale_lower_of_proposition131ii
    S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ) (σ := σ)
      (K := K) (C := C) (M := M) (s := s)
      (by exact_mod_cast hD1) hσ (by linarith) hM hprop
  change suzukiActualT S N D z ≤ _
  exact hlog.trans (hlogmono.trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hlower hC145)))
