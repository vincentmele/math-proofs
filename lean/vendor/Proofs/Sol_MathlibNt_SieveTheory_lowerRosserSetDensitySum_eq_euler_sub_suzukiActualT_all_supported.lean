/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported`, Prove2Me theorem 0be79c54-40c1-5f35-9e42-35f9aaa4624d
  https://prove2.me/theorems/0be79c54-40c1-5f35-9e42-35f9aaa4624d
Submission 0be7d095-ed5e-49da-9281-1c36f9fdf088 by bm,
  submitted 2026-12-23 07:37 UTC, accepted 2026-12-23 07:38 UTC.
Statement by bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported`;
  63 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_RosserChains
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Rosser_LowerRosserSuzukiActualBridge
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiDiscreteParityRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144BaseOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLowerDepthFourMass
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiVnSemanticResolution
import Definitions.Def_TPB_MathlibNt_SieveTheory_LowerSuzukiDiscreteBridge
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

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
/-- For an active odd set, adjoining a new least prime remains active exactly
until the cubic lower-Rosser cutoff `q ^ 3 * ∏ s < D` is crossed. -/
private theorem lowerRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hinsEven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hinsEven)
    rw [hfilterq, Finset.prod_insert hqs] at htest
    simpa only [id_eq, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hcube
    constructor
    · rw [Finset.prod_insert hqs]
      have hqle : q ≤ q ^ 3 := by
        exact Nat.le_pow (by norm_num)
      exact lt_of_le_of_lt
        (by simpa [mul_comm] using Nat.mul_le_mul_left (s.prod id) hqle)
        (by simpa [mul_comm] using hcube)
    · intro p hp hcard
      obtain rfl | hp_s := Finset.mem_insert.mp hp
      · rw [hfilterq, Finset.prod_insert hqs]
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hcube
      · have hpq : ¬p ≤ q := by
          rw [not_le]
          exact lt_of_le_of_ne (hqmin p hp_s)
            (Ne.symm fun h ↦ hqs (h ▸ hp_s))
        have hfilter :
            (insert q s).filter (fun r ↦ p ≤ r) =
              s.filter (fun r ↦ p ≤ r) := by
          simp [Finset.filter_insert, hpq]
        rw [hfilter] at hcard ⊢
        exact hs.2 p hp_s hcard
/-- The abstract odd lower-Rosser boundary is exactly the cubic shell
`D ≤ q ^ 3 * ∏ s` once `q` is the new least prime. -/
private theorem lowerRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      ¬Even s.card ∧
        s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨hodd, hsD, hsAdmissible, hins⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨hodd, hsD, hsAdmissible, hcube⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mp hins
    omega
/-- Exact lower-Rosser one-prime pairing on an active odd tail.  The ordinary
Euler factor survives away from the cubic shell, while crossing the shell
contributes one negative boundary term. -/
private theorem lowerRosserSetWeight_insert_min_pair
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqmin : ∀ p ∈ s, q ≤ p)
    (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  have hactive := lowerRosser_insert_min_active_iff_cube_lt
    hqs hqprime hqmin hodd hs
  have hinseven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  by_cases hcube : s.prod id * q ^ 3 < D
  · have hins := hactive.mpr hcube
    have hboundary : ¬LowerRosserBoundarySet D q s := by
      intro hb
      exact hb.2.2.2 hins
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
    simp [lowerRosserSetWeight, hsprod, hs.2, hinsprod, hodd, hinseven,
      hins.2, hboundary]
    ring
  · have hins : ¬((insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by
      exact fun ha ↦ hcube (hactive.mp ha)
    have hboundary : LowerRosserBoundarySet D q s :=
      ⟨hodd, hs.1, hs.2, hins⟩
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hsprod, hs.2, hodd, hins', hboundary]
/-- Exact one-prime pairing, including inactive and even tails. -/
private theorem lowerRosserSetWeight_insert_min_pair_all
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  by_cases hactive : s.prod id < D ∧ LowerRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hins : (insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hactive.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hactive.2 heven⟩
      have hodd : ¬Even (insert q s).card := by
        rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
        exact not_not_intro heven
      have hboundary : ¬LowerRosserBoundarySet D q s :=
        fun hb ↦ hb.1 heven
      have hsprod : ∏ x ∈ s, x < D := by simpa using hactive.1
      have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
      simp [lowerRosserSetWeight, hsprod, hinsprod, hactive.2, hins.2,
        heven, hodd, hboundary]
      ring
    · exact lowerRosserSetWeight_insert_min_pair
        nu hqs hqprime hqmin heven hactive
  · have hins : ¬((insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s)) := by
      intro ha
      apply hactive
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin ha.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) ha.1
    have hboundary : ¬LowerRosserBoundarySet D q s :=
      fun hb ↦ hactive ⟨hb.2.1, hb.2.2.1⟩
    have hactive' : ¬((∏ x ∈ s, x) < D ∧
        LowerRosserAdmissibleSet D s) := by simpa using hactive
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hactive', hins', hboundary]
/-- Adjoining a new least prime gives the exact Euler factor, minus precisely
its odd cubic-boundary contribution. -/
private theorem lowerRosserSetDensitySum_insert_min
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  unfold lowerRosserSetDensitySum
  rw [Finset.sum_powerset_insert hqP, ← Finset.sum_add_distrib]
  calc
    _ = ∑ s ∈ P.powerset,
        (((1 - nu q) * lowerRosserSetWeight D s -
          if LowerRosserBoundarySet D q s then nu q else 0) *
          ∏ p ∈ s, nu p) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : s ⊆ P := Finset.mem_powerset.mp hs
      have hqs : q ∉ s := fun h ↦ hqP (hsub h)
      rw [Finset.prod_insert hqs]
      calc
        _ = (lowerRosserSetWeight D s +
              nu q * lowerRosserSetWeight D (insert q s)) *
              ∏ p ∈ s, nu p := by ring
        _ = _ := by
          rw [lowerRosserSetWeight_insert_min_pair_all nu hqs hqprime hqD
            (fun p hp ↦ hqmin p (hsub hp))]
    _ = (1 - nu q) *
          ∑ s ∈ P.powerset,
            lowerRosserSetWeight D s * ∏ p ∈ s, nu p -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
      rw [Finset.mul_sum]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        ring
      · rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        split <;> simp_all
/-- Terminal base for the finite normalized lower recursion. -/
private theorem lowerRosserSetRelativeDensity_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    lowerRosserSetRelativeDensity nu D ∅ = 1 := by
  simp [lowerRosserSetRelativeDensity, lowerRosserSetDensitySum,
    lowerRosserSetWeight, LowerRosserAdmissibleSet, hD]
/-- Cubic-shell form of `lowerRosserSetDensitySum_insert_min`. -/
private theorem lowerRosserSetDensitySum_insert_min_cube
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
          ∏ p ∈ s, nu p := by
  rw [lowerRosserSetDensitySum_insert_min nu hqP hqprime hqD hqmin]
  have hfilter :
      P.powerset.filter (LowerRosserBoundarySet D q) =
        P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3) := by
    apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact lowerRosserBoundarySet_iff_cube_le
      (fun h ↦ hqP (hsub h)) hqprime (fun p hp ↦ hqmin p (hsub hp))
  rw [hfilter]
private theorem mem_foldr_insert_iff {x : ℕ} {P : Finset ℕ} :
    ∀ qs : List ℕ, x ∈ qs.foldr insert P ↔ x ∈ P ∨ x ∈ qs
  | [] => by simp
  | q :: qs => by
      rw [List.foldr_cons]
      simp only [Finset.mem_insert, mem_foldr_insert_iff qs, List.mem_cons]
      aesop
/-- Exact finite iteration of the lower Rosser density recurrence.

The list is ordered increasingly, so `foldr insert P` inserts its largest prime
first and its smallest prime last. The formula uses no division by Euler
factors; consequently it needs no positivity or nonvanishing hypothesis on
`1 - nu q`. -/
private theorem lowerRosserSetDensitySum_foldr_insert
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) (qs : List ℕ)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·))
    (hdisjoint : ∀ q ∈ qs, q ∉ P)
    (hbase : ∀ q ∈ qs, ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (qs.foldr insert P) =
      (qs.map (fun q ↦ 1 - nu q)).prod * lowerRosserSetDensitySum nu D P -
        lowerRosserBoundaryAccum nu D P qs := by
  induction qs with
  | nil => simp [lowerRosserBoundaryAccum]
  | cons q qs ih =>
      have hord := List.pairwise_cons.mp hordered
      have hqnot : q ∉ qs.foldr insert P := by
        rw [mem_foldr_insert_iff]
        rintro (hqP | hq)
        · exact hdisjoint q (by simp) hqP
        · exact (Nat.lt_irrefl q) (hord.1 q hq)
      have hqmin : ∀ p ∈ qs.foldr insert P, q ≤ p := by
        intro p hp
        rw [mem_foldr_insert_iff] at hp
        rcases hp with hp | hp
        · exact hbase q (by simp) p hp
        · exact (hord.1 p hp).le
      have ih' := ih
        (fun r hr ↦ hprime r (by simp [hr]))
        (fun r hr ↦ hD r (by simp [hr]))
        hord.2
        (fun r hr ↦ hdisjoint r (by simp [hr]))
        (fun r hr p hp ↦ hbase r (by simp [hr]) p hp)
      rw [List.foldr_cons,
        lowerRosserSetDensitySum_insert_min_cube nu hqnot
          (hprime q (by simp)) (hD q (by simp)) hqmin,
        ih']
      simp only [List.map_cons, List.prod_cons, lowerRosserBoundaryAccum,
        lowerRosserBoundaryMass]
      ring
end MathlibNt.SieveTheory.LinearSieve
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
/-- For nonnegative real cutoffs, the supported primes in `[w,z)` are exactly
those in the natural half-open interval `[⌈w⌉₊,⌈z⌉₊)`. -/
private theorem suzuki_supportedPrimes_real_eq_inter_Ico
    (S : BoundingSieve) {w z : ℝ} (_hw : 0 ≤ w) (_hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors ∩ Finset.Ico ⌈w⌉₊ ⌈z⌉₊ := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
  rw [Nat.ceil_le, Nat.lt_ceil]
/-- Filter-form corollary of the exact real/natural carrier bridge. -/
private theorem suzuki_supportedPrimes_real_eq_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => ⌈w⌉₊ ≤ p ∧ p < ⌈z⌉₊) := by
  rw [suzuki_supportedPrimes_real_eq_inter_Ico S hw hz]
  ext p
  simp
/-- Exact bridge from real cutoffs to natural ceiling cutoffs. In particular,
an integral right endpoint retains the strict condition `p < z`. -/
private theorem suzukiLocalRatio_eq_suzukiSuffixRatio_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    suzukiLocalRatio S w z = suzukiSuffixRatio S ⌈z⌉₊ ⌈w⌉₊ := by
  unfold suzukiLocalRatio suzukiSuffixRatio suzukiSupportedBelow
  rw [suzuki_supportedPrimes_real_eq_ceil S hw hz]
  congr 1
  ext p
  simp [and_assoc, and_left_comm, and_comm]
/-- At a natural right endpoint the ceiling bridge has no off-by-one shift. -/
private theorem suzukiLocalRatio_nat_right
    (S : BoundingSieve) {w : ℝ} (z : ℕ) (hw : 0 ≤ w) :
    suzukiLocalRatio S w (z : ℝ) = suzukiSuffixRatio S z ⌈w⌉₊ := by
  simpa using suzukiLocalRatio_eq_suzukiSuffixRatio_ceil S hw
    (Nat.cast_nonneg z : (0 : ℝ) ≤ z)
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
/-- The first `i + 1` entries of the decreasing enumeration of a finite set are
exactly the entries greater than or equal to its entry at index `i`. -/
private theorem sorted_prefix_toFinset_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    ((s.sort (· ≥ ·)).take (i + 1)).toFinset =
      s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) := by
  symm
  ext q
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hq, hle⟩
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq)
    have hji := (s.sortedGT_sort.getElem_le_getElem_iff).mp hle
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  · intro hq
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hq
    refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)), ?_⟩
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr (by omega)
/-- The filtered prefix through index `i` has exactly `i + 1` entries. -/
private theorem sorted_prefix_card_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi,
    List.toFinset_card_of_nodup (Finset.sort_nodup s (· ≥ ·)).take,
    List.length_take]
  exact Nat.min_eq_left (by omega)
/-- Product form of `sorted_prefix_toFinset_eq_filter_ge`: the filtered Rosser
prefix is the product of the preceding entries and the entry at `i`. -/
private theorem sorted_prefix_prod_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).prod id =
      ((s.sort (· ≥ ·)).take i).prod * (s.sort (· ≥ ·))[i] := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi]
  rw [List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·)).take]
  simp only [List.map_id_fun, id_eq]
  rw [← List.take_concat_get hi, List.prod_concat]
/-- The lower Rosser admissibility test in canonical chain coordinates. In the
strictly decreasing enumeration, precisely the odd zero-based indices are
tested by the cubic prefix inequalities. -/
private theorem lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    LowerRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), ¬Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi hodd
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard, Nat.even_add_one]
      exact hodd
    have htest := hs p hp heven
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp heven
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even i := by
      rw [hcard, Nat.even_add_one] at heven
      exact heven
    have htest := hs i hi hodd
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
/-- A lower boundary subset is equivalent to its canonical strictly decreasing,
odd-length boundary chain. -/
private theorem lowerRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      LowerRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [lowerRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨hodd, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · intro i hi
      exact lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, hodd, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · apply lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiOdd
      exact hadm ⟨i, hi⟩ hiOdd
    · simpa [hprod] using hcube
private theorem lt_ceilDiv_iff_mul_lt_nat
    {D c n : ℕ} (hc : 0 < c) :
    n < D ⌈/⌉ c ↔ c * n < D := by
  rw [← not_le, ceilDiv_le_iff_le_mul hc]
  omega
/-- A singleton lower Rosser boundary chain has no internal cubic test; only
level activity and the terminal boundary remain. -/
private theorem lowerRosserBoundaryChain_singleton_iff {D q p : ℕ} :
    LowerRosserBoundaryChain D q [p] ↔
      p < D ∧ D ≤ p * q ^ 3 := by
  constructor
  · rintro ⟨_, _, hprod, _, hterminal⟩
    simpa using And.intro hprod hterminal
  · rintro ⟨hpD, hterminal⟩
    refine ⟨?_, by simp, by simpa using hpD, ?_, by simpa using hterminal⟩
    · simp [List.sortedGT_iff_pairwise]
    · intro i hiOdd
      fin_cases i
      simp at hiOdd
/-- Removing the first two entries of a positive lower Rosser boundary chain
produces the exact residual lower chain at the ceiling-divided level.  The
peeled pair contributes the first odd-index test `p₀ * p₁^3 < D`. -/
private theorem lowerRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ * p₁ ^ 3 < D ∧
        LowerRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, hodd, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨1, by simp⟩ (by norm_num)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using hodd
      · apply (lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiOdd
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjOdd : ¬Even j.val := by
          simpa [j, Nat.even_add] using hiOdd
        have h := hprefix j hjOdd
        apply (lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, hodd, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using hodd
    · have h := (lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiOdd
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simp at hiOdd
      | succ i =>
          cases i with
          | zero => simpa using hhead
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjOdd : ¬Even j.val := by
                simpa [j, Nat.even_add] using hiOdd
              have h := (lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjOdd)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h
/-- Exact membership characterization for the finite lower-boundary chain
carrier. -/
private theorem mem_lowerRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ lowerRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        LowerRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (lowerRosserBoundarySet_iff_sorted_chain
        (fun hqu => hqs (Finset.mem_powerset.mp hup.1 hqu)) hqprime
        (fun p hp => hqmin p (Finset.mem_powerset.mp hup.1 hp))).mp hup.2
  · rintro ⟨hnodup, hsorted, hsub, hchain⟩
    let u := l.toFinset
    have hsort : u.sort (· ≥ ·) = l :=
      (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr
        hsorted.sortedGE.pairwise
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, hsort⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    apply (lowerRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain
/-- Exact injective finite reindexing of the lower-boundary powerset sum by
canonical odd decreasing chains. -/
private theorem sum_lowerRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (LowerRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map w).prod := by
  rw [lowerRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this
/-- Every lower boundary chain belongs to a unique odd-depth slice. -/
private theorem lowerRosserBoundaryChains_exists_unique_depth
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ lowerRosserBoundaryChains D q P) :
    ∃! k : ℕ, l.length = 2 * k + 1 := by
  have hodd : ¬Even l.length := by
    unfold lowerRosserBoundaryChains at hl
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hl
    simpa using (Finset.mem_filter.mp hs).2.1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  refine ⟨k, hk, ?_⟩
  intro j hj
  omega
/-- The singleton lower-boundary density is exactly the one-prime terminal
cubic shell. -/
private theorem lowerRosserBoundaryChainsFixedPairDepth0Density_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqs : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P 0 =
      ∑ p ∈ P.filter (fun p => p < D ∧ D ≤ p * q ^ 3), nu p := by
  classical
  have hcarrier :
      (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0 + 1) =
        (P.filter (fun p => p < D ∧ D ≤ p * q ^ 3)).image
          (fun p => [p]) := by
    ext l
    constructor
    · intro hl
      have hparts := Finset.mem_filter.mp hl
      have hlen : l.length = 1 := by simpa using hparts.2
      have hshape : ∃ p, l = [p] := by
        cases l with
        | nil => simp at hlen
        | cons p tail =>
            cases tail with
            | nil => exact ⟨p, rfl⟩
            | cons p' tail' => simp at hlen
      obtain ⟨p, rfl⟩ := hshape
      have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1 hparts.1
      apply Finset.mem_image.mpr
      refine ⟨p, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨hmem.2.2.1 (by simp), ?_⟩
      exact lowerRosserBoundaryChain_singleton_iff.mp hmem.2.2.2
    · intro hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      have hp' := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, by simp⟩
      have hchain := lowerRosserBoundaryChain_singleton_iff.mpr hp'.2
      refine ⟨by simp, hchain.1, ?_, hchain⟩
      simpa using hp'.1
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density, hcarrier,
    Finset.sum_image]
  · simp
  · intro p hp r hr hpr
    simpa using hpr
/-- Exact carrier recursion for positive pair-depth lower Rosser boundary
chains.  Peeling the two largest selected primes shifts source index by two. -/
private theorem mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1) + 1) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k + 1) := by
  constructor
  · intro hl
    have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1
      (Finset.mem_filter.mp hl).1
    have hlen := (Finset.mem_filter.mp hl).2
    cases l with
    | nil => simp at hlen
    | cons p₀ tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            omega
        | cons p₁ xs =>
            have hp₀P : p₀ ∈ P := hmem.2.2.1 (by simp)
            have hp₁P : p₁ ∈ P := hmem.2.2.1 (by simp)
            have hrec := (lowerRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_lowerRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
            · intro hq
              exact hqs (Finset.mem_filter.mp hq).1
            · intro p hp
              exact hqmin p (Finset.mem_filter.mp hp).1
            · refine ⟨hmem.1.of_cons.of_cons, hrec.2.2.2.1, ?_, hrec.2.2.2⟩
              intro p hp
              exact Finset.mem_filter.mpr
                ⟨hmem.2.2.1 (by simp [hp]), hrec.2.1 p (by simpa using hp)⟩
            · simp only [List.length_cons] at hlen
              omega
  · rintro ⟨p₀, hp₀P, p₁, hp₁P, h10, hhead, xs, rfl, hxs⟩
    have hxsMem := (mem_lowerRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (lowerRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
    · refine ⟨?_, hchain.1, ?_, hchain⟩
      · simp only [List.nodup_cons]
        constructor
        · intro hp₀
          simp only [List.mem_cons] at hp₀
          rcases hp₀ with rfl | hp₀
          · exact (Nat.ne_of_gt h10) rfl
          · exact (Nat.ne_of_gt ((hxslt p₀ hp₀).trans h10)) rfl
        · constructor
          · exact fun hp₁ => (Nat.ne_of_gt (hxslt p₁ hp₁)) rfl
          · exact hxsMem.1
      · intro p hp
        simp only [List.mem_toFinset, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hp₀P
        · exact hp₁P
        · exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).1
    · have hlen := (Finset.mem_filter.mp hxs).2
      simp only [List.length_cons]
      omega
/-- Exact two-prime successor recurrence for lower fixed-pair-depth density. -/
private theorem lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P (k + 1) =
      ∑ p₀ ∈ P,
        ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          nu p₀ * nu p₁ *
            lowerRosserBoundaryChainsFixedPairDepth0Density nu
              (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (lowerRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1) + 1)
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D)).sigma fun p₁ =>
        (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k + 1)
  let encode : List ℕ → (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) := fun l =>
    match l with
    | p₀ :: p₁ :: xs => ⟨p₀, ⟨p₁, xs⟩⟩
    | _ => ⟨0, ⟨0, []⟩⟩
  let decode : (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) → List ℕ := fun b =>
    b.1 :: b.2.1 :: b.2.2
  have hsum :
      ∑ l ∈ A, (l.map nu).prod =
        ∑ b ∈ B, nu b.1 * nu b.2.1 * (b.2.2.map nu).prod := by
    apply Finset.sum_bij' (fun l _ => encode l) (fun b _ => decode b)
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [lowerRosserBoundaryChainsFixedPairDepth0Density, Finset.mul_sum]
end MathlibNt.SieveTheory.LinearSieve
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
/-- Exact terminal-prime externalization.  This is Suzuki's finite prime sum,
not merely an upper bound or an asymptotic identification. -/
private theorem lowerSuzukiNormalizedLayer_eq_primeSum
    (S : BoundingSieve) (D w z k : ℕ) :
    lowerSuzukiNormalizedLayer S D w z k =
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => w ≤ q),
        S.nu q * suzukiSuffixRatio S z q *
          lowerSuzukiDiscreteKernel S D z k q := by
  rfl
/-- The exact carrier left after peeling the two largest stored primes. -/
private theorem lowerSuzuki_residualCarrier
    (S : BoundingSieve) {z q p₁ : ℕ} (hp₁z : p₁ < z) :
    ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
        (fun p => p < p₁) =
      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
  ext p
  simp only [suzukiSupportedBelow, mem_filter]
  constructor
  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩
/-- Exact one-pair recurrence for the discrete kernel.  No analytic assumption
is used.  Notice that the residual cutoff is `p₁`, not `z`; this is the finite
carrier refinement hidden by continuous notation. -/
private theorem lowerSuzukiDiscreteKernel_succ
    (S : BoundingSieve) {D z q : ℕ}
    (hq : q ∈ suzukiSupportedBelow S z) (k : ℕ) :
    lowerSuzukiDiscreteKernel S D z (k + 1) q =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
        ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
            (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          S.nu p₀ * S.nu p₁ *
            lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqS : q ∈ S.prodPrimes.primeFactors := (mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqnot : q ∉ P := by simp [P]
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (mem_filter.mp hp).2.le
  rw [lowerSuzukiDiscreteKernel]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    S.nu hqnot hqprime hprime hqmin k]
  apply sum_congr rfl
  intro p₀ hp₀
  apply sum_congr rfl
  intro p₁ hp₁
  have hp₁P : p₁ ∈ P := (mem_filter.mp hp₁).1
  have hp₁z : p₁ < z := (mem_filter.mp (mem_filter.mp hp₁P).1).2
  rw [lowerSuzukiDiscreteKernel, lowerSuzuki_residualCarrier S hp₁z]
end MathlibNt.SieveTheory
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
open SwitchingPrinciple
@[simp] private theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl
/-- The elementary support cutoff used to erase Suzuki's lower outer cutoff.
It includes the natural boundary with `≤`: strictness comes from `p < z`. -/
private theorem suzukiSourceV_eq_zero_of_pow_le_allDepth
    (S : BoundingSieve) (n D z : ℕ) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp with ⟨hpSupport, hDp⟩
          have hpSupport' :
              (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
            simpa [suzukiSupportedBelow] using hpSupport
          have hpz : p < z := hpSupport'.2
          have hpow : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ 3 ≤ D := by simpa using hzD
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega : 0 < n + 1)]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
          rcases hp with ⟨⟨hpP, hpz⟩, hDp, _⟩
          have hpow : p ^ ((n + 2) + 2) < z ^ ((n + 2) + 2) :=
            Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ ((n + 2) + 2) ≤ D := by
            convert hzD using 1
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
/-- For a positive predecessor, the lower carrier may be erased by support
vanishing.  In odd outer depth the Case-I boundary `z³ ≤ D` also makes the
source upper cutoff automatic. -/
private theorem suzukiSourceV_succ_eq_unrestricted
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddBoundary : Odd (n + 1) → z ^ 3 ≤ D) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpSupport hpNotCarrier
    have hpSupport' :
        (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
    have hpz : p < z := hpSupport'.2
    have hpPrime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      exact hpSupport'.1
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hp0 : 0 < p := by omega
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      have hpz3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
      exact hpz3.trans_le (hOddBoundary hodd)
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩,
        hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have := Nat.lt_of_not_ge hLowerFails
      convert this using 1
    have hDceil : D ≤ p * (D ⌈/⌉ p) :=
      (ceilDiv_le_iff_le_mul hp0).1 le_rfl
    have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hp0).2 hlt
      have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ (n + 3) := by congr 1
      rw [hpowsucc] at hmul
      omega
    rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]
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
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
private theorem supportedBelow_pos {S : BoundingSieve} {z p : ℕ}
    (hp : p ∈ suzukiSupportedBelow S z) : 0 < p := by
  have hpP : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hp).1
  exact (Nat.prime_of_mem_primeFactors hpP).pos
/-- At every odd outer depth, the source lower cutoff is redundant: whenever
it fails, the remaining even layer vanishes.  The odd cubic upper cutoff is the
only active outer condition. -/
private theorem suzukiSourceV_odd_succ_eq_upper_only
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n) (hodd : Odd (n + 1)) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2.2 hodd⟩
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpUpper hpNotCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S z :=
      (Finset.mem_filter.mp hpUpper).1
    have hpPos := supportedBelow_pos hpSupport
    have hUpper : p ^ 3 < D := (Finset.mem_filter.mp hpUpper).2
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mp hpSupport, hLower, fun _ => hUpper⟩
    have hvanish : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hceil : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hpPos).2 hceil
      have hDceil : D ≤ p * (D ⌈/⌉ p) :=
        (ceilDiv_le_iff_le_mul hpPos).1 le_rfl
      have hpowsucc : p * p ^ (n + 2) = p ^ ((n + 1) + 2) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ ((n + 1) + 2) := rfl
      rw [hpowsucc] at hmul
      exact hLowerFails (hDceil.trans hmul.le)
    rw [suzukiSourceV_eq_zero_of_pow_le S hn hvanish, mul_zero]
/-- General Suzuki/lower-Rosser layer correspondence.  The inductive invariant
is that the current divided level is retained literally; odd outer depths add
`p³ < D`, even outer depths add no test, and depth one closes with `D ≤ q³`. -/
private theorem suzukiSourceV_eq_lowerRosserBoundaryLayerMass
    (S : BoundingSieve) (n D z : ℕ) (hn : 0 < n) :
    suzukiSourceV S n D z = lowerRosserBoundaryLayerMass S n D z := by
  induction n using Nat.strong_induction_on generalizing D z with
  | h n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => simp [lowerRosserBoundaryLayerMass, suzukiSourceV_one]
          | succ n =>
              have hstep (prime : ℕ) :
                  suzukiSourceV S (n + 1) (D ⌈/⌉ prime) prime =
                    lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ prime) prime :=
                ih (n + 1) (by omega) (D ⌈/⌉ prime) prime (by omega)
              by_cases hodd : Odd (n + 2)
              · rw [suzukiSourceV_odd_succ_eq_upper_only S (by omega) hodd]
                simp only [lowerRosserBoundaryLayerMass, if_pos hodd, hstep]
              · rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
                    (fun h => (hodd h).elim)]
                simp only [lowerRosserBoundaryLayerMass, if_neg hodd, hstep]
/-- Every positive even Suzuki layer is the corresponding lower-Rosser boundary
layer. -/
private theorem suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiSourceV S (2 * (m + 1)) D z =
      lowerRosserEvenBoundaryLayerMass S m D z := by
  unfold lowerRosserEvenBoundaryLayerMass
  exact suzukiSourceV_eq_lowerRosserBoundaryLayerMass S _ D z (by omega)
/-- At arbitrary even truncation, `suzukiActualT` is exactly the finite sum of
all lower-Rosser boundary layers through depth `2m`. -/
private theorem suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiActualT S (2 * m) D z =
      ∑ k ∈ Finset.range m, lowerRosserEvenBoundaryLayerMass S k D z := by
  induction m with
  | zero => simp [suzukiActualT]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        suzukiActualT_add_two,
        show 2 * m + 2 = 2 * (m + 1) by omega,
        suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass,
        ih]
      simp [Finset.sum_range_succ, add_comm]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
@[simp] private theorem suzukiSupportedBelowList_toFinset (S : BoundingSieve) (z : ℕ) :
    (suzukiSupportedBelowList S z).toFinset = suzukiSupportedBelow S z := by
  exact Finset.sort_toFinset _ _
private theorem foldr_insert_empty_eq_toFinset : ∀ qs : List ℕ,
    qs.foldr insert ∅ = qs.toFinset
  | [] => by simp
  | q :: qs => by simp [foldr_insert_empty_eq_toFinset qs]
private theorem lowerRosserBoundaryAccum_list_expansion
    (nu : ℕ → ℝ) (D : ℕ) : ∀ qs : List ℕ,
    qs.Nodup → qs.Pairwise (· < ·) →
    lowerRosserBoundaryAccum nu D ∅ qs =
      ∑ q ∈ qs.toFinset,
        nu q * (∏ r ∈ qs.toFinset.filter (fun r => r < q), (1 - nu r)) *
          lowerRosserBoundaryMass nu D q
            (qs.toFinset.filter (fun r => q < r))
  | [], _, _ => by simp [lowerRosserBoundaryAccum]
  | q :: qs, hnodup, hsorted => by
      have hn := List.nodup_cons.mp hnodup
      have hs := List.pairwise_cons.mp hsorted
      rw [lowerRosserBoundaryAccum,
        lowerRosserBoundaryAccum_list_expansion nu D qs hn.2 hs.2]
      have hqnot : q ∉ qs.toFinset := by simpa using hn.1
      simp only [List.toFinset_cons]
      have hlt : ∀ r ∈ qs.toFinset, q < r := by
        intro r hr
        exact hs.1 r (by simpa using hr)
      have hqPrefix : (insert q qs.toFinset).filter (fun r => r < q) = ∅ := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · omega
          · exact False.elim ((Nat.not_lt_of_ge (hlt r hr).le) hrq)
        · intro h
          simp at h
      have hqSuffix : (insert q qs.toFinset).filter (fun r => q < r) = qs.toFinset := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hqr⟩
          · omega
          · exact hr
        · intro hr
          exact ⟨Or.inr hr, hlt r hr⟩
      rw [Finset.sum_insert hqnot, hqPrefix, hqSuffix,
        foldr_insert_empty_eq_toFinset]
      simp only [Finset.prod_empty]
      have htail :
          (∑ r ∈ qs.toFinset,
            nu r * (∏ a ∈ (insert q qs.toFinset).filter (fun a => a < r),
              (1 - nu a)) *
              lowerRosserBoundaryMass nu D r
                ((insert q qs.toFinset).filter (fun a => r < a))) =
          (1 - nu q) *
            ∑ r ∈ qs.toFinset,
              nu r * (∏ a ∈ qs.toFinset.filter (fun a => a < r), (1 - nu a)) *
                lowerRosserBoundaryMass nu D r
                  (qs.toFinset.filter (fun a => r < a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hqr := hlt r hr
        have hqnotPrefix : q ∉ qs.toFinset.filter (fun a => a < r) := by simp [hn.1]
        have hprefix :
            (insert q qs.toFinset).filter (fun a => a < r) =
              insert q (qs.toFinset.filter (fun a => a < r)) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, har⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha, har⟩
          · rintro (rfl | ⟨ha, har⟩)
            · exact ⟨Or.inl rfl, hqr⟩
            · exact ⟨Or.inr ha, har⟩
        have hsuffix :
            (insert q qs.toFinset).filter (fun a => r < a) =
              qs.toFinset.filter (fun a => r < a) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, hra⟩
            · exact False.elim ((Nat.not_lt_of_ge hqr.le) hra)
            · exact ⟨ha, hra⟩
          · rintro ⟨ha, hra⟩
            exact ⟨Or.inr ha, hra⟩
        rw [hprefix, hsuffix, Finset.prod_insert hqnotPrefix]
        ring
      rw [htail]
      ring
private theorem lowerRosserBoundaryMass_eq_sum_chains
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map nu).prod := by
  unfold lowerRosserBoundaryMass
  rw [← sum_lowerRosserBoundary_eq_sum_chains D q P nu]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact (lowerRosserBoundarySet_iff_cube_le
      (fun h => hqP (hsub h)) hqprime
      (fun p hp => hqmin p (hsub hp))).symm
  · intro s hs
    rfl
/-- Every finite boundary powerset mass is the sum of all its exact even source
layers.  The range `P.card + 1` is a structural support bound, not a fixed-depth
replacement. -/
private theorem lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ k ∈ Finset.range (P.card + 1),
        lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k := by
  rw [lowerRosserBoundaryMass_eq_sum_chains nu hqP hqprime hqmin]
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨k, hk, huniq⟩ := lowerRosserBoundaryChains_exists_unique_depth hl
  obtain ⟨hnodup, _, hlsub, _⟩ :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  have hkRange : k ∈ Finset.range (P.card + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j hj hjk
    simp only [ite_eq_right_iff]
    intro hjlen
    exact False.elim (hjk (huniq j hjlen))
  · intro hknot
    exact False.elim (hknot hkRange)
/-- Exact expansion of the production accumulator over its canonical supported
prime list.  The prefix Euler product is the source terminal factor. -/
private theorem lowerRosserBoundaryAccum_supportedBelow_eq_primeSum
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r)) := by
  classical
  rw [lowerRosserBoundaryAccum_list_expansion S.nu D
    (suzukiSupportedBelowList S z)
    (Finset.sort_nodup _ _) (Finset.sortedLT_sort _).pairwise,
    suzukiSupportedBelowList_toFinset]
  apply Finset.sum_congr rfl
  intro q hq
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  apply congrArg (fun x : ℝ => S.nu q * x *
    lowerRosserBoundaryMass S.nu D q
      ((suzukiSupportedBelow S z).filter (fun r => q < r)))
  unfold sourceDiscreteEuler
  apply Finset.prod_congr
  · unfold suzukiSupportedBelow
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrS, hrz⟩, hrq⟩
      exact ⟨hrS, hrq⟩
    · rintro ⟨hrS, hrq⟩
      exact ⟨⟨hrS, hrq.trans hqz⟩, hrq⟩
  · intro r hr
    rfl
/-- Successive ceiling divisions by positive divisors equal division by their product. -/
private theorem ceilDiv_ceilDiv_eq {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hb).2
    apply (ceilDiv_le_iff_le_mul ha).2
    rw [← mul_assoc]
    exact (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).1 le_rfl
  · apply (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).2
    rw [mul_assoc]
    exact (ceilDiv_le_iff_le_mul ha).1
      ((ceilDiv_le_iff_le_mul hb).1 le_rfl)
private theorem lowerRosserEvenBoundaryLayerMass_succ_pair
    (S : BoundingSieve) (k D z : ℕ) :
    lowerRosserEvenBoundaryLayerMass S (k + 1) D z =
      ∑ p₀ ∈ suzukiSupportedBelow S z,
        S.nu p₀ *
          ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
              (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
            S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
              ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ := by
  unfold lowerRosserEvenBoundaryLayerMass
  rw [show 2 * (k + 1 + 1) = (2 * k + 2) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [if_neg (show ¬ Odd (2 * k + 2 + 2) from
    Nat.not_odd_iff_even.mpr
      (show Even (2 * k + 2 + 2) from ⟨k + 2, by omega⟩))]
  apply Finset.sum_congr rfl
  intro p₀ hp₀
  congr 1
  rw [show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [if_pos (show Odd (2 * k + 1 + 2) from ⟨k + 1, by omega⟩)]
  rfl
/-- Exact all-depth layer bridge: pair depth `k` is Suzuki source depth
`2*(k+1)`, with no fixed-depth truncation. -/
private theorem lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hzD : z ≤ D) :
    lowerRosserEvenBoundaryLayerMass S k D z =
      lowerSuzukiUnnormalizedLayer S D z k := by
  induction k using Nat.strong_induction_on generalizing D z with
  | h k ih =>
      cases k with
      | zero =>
          classical
          unfold lowerRosserEvenBoundaryLayerMass lowerSuzukiUnnormalizedLayer
          simp only [lowerRosserBoundaryLayerMass, if_neg (by norm_num : ¬ Odd 2)]
          simp_rw [Finset.mul_sum]
          have hreindex :
              (∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S p).filter
                    (fun q => D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q)) =
              ∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S z).filter
                    (fun q => q < p ∧ D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q) := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr
            · ext q
              simp only [suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hqS, hqp⟩, hDq⟩
                exact ⟨⟨hqS, hqp.trans (Finset.mem_filter.mp hp).2⟩, hqp, hDq⟩
              · rintro ⟨⟨hqS, hqz⟩, hqp, hDq⟩
                exact ⟨⟨hqS, hqp⟩, hDq⟩
            · intro q hq
              rfl
          rw [hreindex]
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q hq
          have hqprime : q.Prime :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hqnot : q ∉ (suzukiSupportedBelow S z).filter (fun p => q < p) := by simp
          have hqmin : ∀ p ∈ (suzukiSupportedBelow S z).filter (fun p => q < p), q ≤ p := by
            intro p hp
            exact (Finset.mem_filter.mp hp).2.le
          rw [lowerSuzukiDiscreteKernel,
            lowerRosserBoundaryChainsFixedPairDepth0Density_zero
              S.nu hqnot hqprime hqmin]
          have hcarrier :
              (suzukiSupportedBelow S z).filter
                  (fun p => q < p ∧ D ⌈/⌉ p ≤ q ^ 3) =
                ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
                  (fun p => p < D ∧ D ≤ p * q ^ 3) := by
            ext p
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpSupport, hqp, hceil⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              have hpD : p < D :=
                (Finset.mem_filter.mp hpSupport).2.trans_le hzD
              exact ⟨⟨hpSupport, hqp⟩, hpD,
                (ceilDiv_le_iff_le_mul hp0).1 hceil⟩
            · rintro ⟨⟨hpSupport, hqp⟩, hpD, hmul⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              exact ⟨hpSupport, hqp, (ceilDiv_le_iff_le_mul hp0).2 hmul⟩
          rw [← Finset.sum_filter, hcarrier, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
      | succ k =>
          classical
          rw [lowerRosserEvenBoundaryLayerMass_succ_pair]
          have hleft :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
                      ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            congr 1
            apply Finset.sum_congr rfl
            intro p₁ hp₁
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
            have hp₁bound : p₁ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
              by_contra hn
              have hceil : (D ⌈/⌉ p₀) ⌈/⌉ p₁ ≤ p₁ :=
                (Nat.lt_of_not_ge hn).le
              have hsmall := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hceil
              have hlarge := (Finset.mem_filter.mp hp₁).2
              nlinarith [hp₁prime.two_le]
            rw [ih k (Nat.lt_succ_self k) ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hp₁bound,
              ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]
          rw [hleft]
          have hcanonical :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                        S.nu q * sourceDiscreteEuler S q *
                          lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            apply congrArg (fun x : ℝ => S.nu p₀ * x)
            apply Finset.sum_congr
            · apply Finset.ext
              intro p₁
              simp only [Finset.mem_filter, suzukiSupportedBelow]
              have hcut : p₁ ^ 3 < D ⌈/⌉ p₀ ↔ p₀ * p₁ ^ 3 < D := by
                rw [← not_le, ceilDiv_le_iff_le_mul hp₀pos]
                omega
              constructor
              · rintro ⟨⟨hp₁S, hp₁p₀⟩, hceil⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩, hp₁p₀, hcut.mp hceil⟩
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, hprod⟩
                exact ⟨⟨hp₁S, hp₁p₀⟩, hcut.mpr hprod⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2.1
              have hp₁z : p₁ < z :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
              unfold lowerSuzukiUnnormalizedLayer
              apply congrArg (fun x : ℝ => S.nu p₁ * x)
              apply Finset.sum_congr
              · apply Finset.ext
                intro q
                simp only [Finset.mem_filter, suzukiSupportedBelow]
                constructor
                · intro hq
                  rcases hq with ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩, hqp₁⟩
                · intro hq
                  rcases hq with ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
              · intro q hq
                rfl
          rw [hcanonical]
          unfold lowerSuzukiUnnormalizedLayer
          have hswapInner (p₀ : ℕ) :
              (∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                    (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                S.nu p₁ *
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                    S.nu q * sourceDiscreteEuler S q *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) =
              ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                      (fun p => q < p)).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            calc
              _ = ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  simp_rw [Finset.mul_sum]
              _ = ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  apply Finset.sum_comm'
                  intro p₁ q
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
                    exact ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩,
                      hqz, hqp₁.trans hp₁p₀⟩
                  · rintro ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩, hqz, hqp₀⟩
                    exact ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
              _ = _ := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p₁ hp₁
                  ring
          simp_rw [hswapInner]
          have hright :
              (∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  lowerSuzukiDiscreteKernel S D z (k + 1) q) =
              ∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₀ * S.nu p₁ *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [lowerSuzukiDiscreteKernel_succ S hq k]
          rw [hright]
          calc
            _ = ∑ p₀ ∈ suzukiSupportedBelow S z,
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                simp_rw [Finset.mul_sum]
            _ = ∑ q ∈ suzukiSupportedBelow S z,
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                apply Finset.sum_comm'
                intro p₀ q
                simp only [Finset.mem_filter]
                tauto
            _ = _ := by
                apply Finset.sum_congr rfl
                intro q hq
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₀ hp₀
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₁ hp₁
                ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
/-- An exact pair-depth slice vanishes once the pair-depth itself exceeds the
finite stored-prime carrier.  This intentionally weak cutoff is enough to put
all terminal-prime slices over one common finite range. -/
private theorem lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p)
    (hk : P.card < k) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k = 0 := by
  classical
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  apply Finset.sum_eq_zero
  intro l hl
  have hl' := Finset.mem_filter.mp hl
  have hnodup : l.Nodup :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl'.1 |>.1
  have hlsub : l.toFinset ⊆ P := by
    unfold lowerRosserBoundaryChains at hl'
    obtain ⟨s, hs, hsort⟩ := Finset.mem_image.mp hl'.1
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    simpa [← hsort] using hsub
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  omega
/-- The powerset boundary at every supported terminal prime may be summed over
one common finite pair-depth range. -/
private theorem lowerRosserBoundaryMass_eq_sum_commonPairDepth
    (S : BoundingSieve) {D z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    lowerRosserBoundaryMass S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiDiscreteKernel S D z k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqprime : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqP : q ∉ P := by simp [P]
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.le
  rw [lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    S.nu hqP hqprime hqmin]
  have hsub : P ⊆ suzukiSupportedBelow S z := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hcard : P.card + 1 ≤ (suzukiSupportedBelow S z).card + 1 := by
    exact Nat.succ_le_succ (Finset.card_le_card hsub)
  apply Finset.sum_subset (Finset.range_mono hcard)
  intro k hkGlobal hkLocal
  have hklt : P.card < k := by
    simp only [Finset.mem_range] at hkGlobal hkLocal
    omega
  change lowerSuzukiDiscreteKernel S D z k q = 0
  unfold lowerSuzukiDiscreteKernel
  exact lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    S.nu hqP hqprime hqmin hklt
/-- The canonical lower-Rosser accumulator is exactly the finite sum of every
unnormalized Suzuki pair-depth layer.  There is no analytic or truncation
premise: `card + 1` is a complete finite-support cutoff. -/
private theorem lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiUnnormalizedLayer S D z k := by
  classical
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_primeSum]
  calc
    (∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r))) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
            lowerSuzukiDiscreteKernel S D z k q) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [lowerRosserBoundaryMass_eq_sum_commonPairDepth S hq]
    _ = ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiUnnormalizedLayer S D z k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold lowerSuzukiUnnormalizedLayer
            rfl
/-- The exact terminal-factor identity.  Multiplication by the full Euler
product converts the normalized suffix ratio into the Euler product strictly
below the terminal prime. -/
private theorem sourceDiscreteEuler_mul_suzukiSuffixRatio
    (S : BoundingSieve) {z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    sourceDiscreteEuler S z * suzukiSuffixRatio S z q =
      sourceDiscreteEuler S q := by
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  have hreal := suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S
    (show (q : ℝ) < (z : ℝ) by exact_mod_cast hqz)
  have hVz : suzukiVProduct S (z : ℝ) = sourceDiscreteEuler S z := by
    unfold suzukiVProduct sourceDiscreteEuler suzukiSupportedBelow
    congr 1
    ext p
    simp
  have hratio : suzukiLocalRatio S (q : ℝ) (z : ℝ) =
      suzukiSuffixRatio S z q := by
    rw [suzukiLocalRatio_nat_right S z (by positivity : (0 : ℝ) ≤ (q : ℝ))]
    norm_num
  simpa [hVz, hratio] using hreal
/-- Exact normalization of each pair-depth layer.  The coefficient is the full
finite Euler product `sourceDiscreteEuler S z`; no suffix ratio is substituted
for the accumulator's terminal factor. -/
private theorem lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer
    (S : BoundingSieve) (D z k : ℕ) :
    lowerSuzukiUnnormalizedLayer S D z k =
      sourceDiscreteEuler S z * lowerSuzukiNormalizedLayer S D 0 z k := by
  classical
  rw [lowerSuzukiNormalizedLayer_eq_primeSum]
  simp only [Nat.zero_le, Finset.filter_true]
  rw [Finset.mul_sum]
  unfold lowerSuzukiUnnormalizedLayer
  apply Finset.sum_congr rfl
  intro q hq
  rw [← sourceDiscreteEuler_mul_suzukiSuffixRatio S hq]
  ring
/-- Hence the canonical accumulator is the full Euler product times the finite
sum of normalized lower Suzuki layers. -/
private theorem lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]
/-- Exact finite normalization identity for Suzuki's actual even parity sum. -/
private theorem suzukiActualT_even_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * m) D z =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range m, lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer S D z k hzD,
    lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]
/-- Once all finite supported depths are included, the actual Suzuki parity sum
is literally the canonical lower-Rosser accumulator. -/
private theorem suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    (S : BoundingSieve) (D z : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z =
      lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) := by
  rw [suzukiActualT_even_eq_euler_mul_sum_normalizedLayers S D z _ hzD,
    lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve
open SwitchingPrinciple

/-- Iterating the one-prime recurrence expands the lower density as the full
Euler product minus an explicit recursively weighted sum of odd cubic boundary
layers.  The list is increasing, so its head is the least prime inserted last. -/
private theorem lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum
    (S : BoundingSieve) {D z : ℕ} (qs : List ℕ)
    (hcarrier : qs.toFinset = suzukiSupportedBelow S z)
    (hprime : ∀ q ∈ qs, q.Prime) (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·)) (hD1 : 1 < D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        lowerRosserBoundaryAccum S.nu D (∅ : Finset ℕ) qs := by
  have hfoldAll : ∀ ls : List ℕ, ls.foldr insert ∅ = ls.toFinset := by
    intro ls
    induction ls with
    | nil => simp
    | cons q ls ih => simp [ih]
  have hfold := hfoldAll qs
  have hiter := lowerRosserSetDensitySum_foldr_insert
    S.nu D (∅ : Finset ℕ) qs hprime hD hordered (by simp) (by simp)
  rw [hfold, hcarrier] at hiter
  have hbase : lowerRosserSetDensitySum S.nu D ∅ = 1 := by
    have hrel := lowerRosserSetRelativeDensity_empty S.nu hD1
    simpa [lowerRosserSetRelativeDensity] using hrel
  have hprod : (qs.map (fun q => 1 - S.nu q)).prod =
      sourceDiscreteEuler S z := by
    rw [← List.prod_toFinset (fun q => 1 - S.nu q) hordered.nodup,
      hcarrier]
    rfl
  rw [hbase, hprod, mul_one] at hiter
  exact hiter
end MathlibNt.SieveTheory
end

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple



theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    (S : BoundingSieve) {D z : ℕ} (hD1 : 1 < D) (hzD : z ≤ D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z := by
  let qs := suzukiSupportedBelowList S z
  have hcarrier : qs.toFinset = suzukiSupportedBelow S z := by
    exact suzukiSupportedBelowList_toFinset S z
  have hprime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1
  have hqD : ∀ q ∈ qs, q < D := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact (Finset.mem_filter.mp hq').2.trans_le hzD
  have hordered : qs.Pairwise (· < ·) := by
    exact (Finset.sortedLT_sort (suzukiSupportedBelow S z)).pairwise
  rw [lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum S qs hcarrier
    hprime hqD hordered hD1]
  rw [← suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    S D z hzD]
