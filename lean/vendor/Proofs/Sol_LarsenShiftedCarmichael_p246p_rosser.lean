/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_rosser`, Prove2Me theorem daabeb1b-2f40-5973-a9c2-da55178bbbf5
  https://prove2.me/theorems/daabeb1b-2f40-5973-a9c2-da55178bbbf5
Submission 2a0b8ddd-1bfe-4a0c-88d0-2538131ab924 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC.
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_rosser`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_AnalyticNumberTheory_Sieve_LinearSieve
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Theorems.Thm_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget

/-!
The lower Rosser sieve as a lower bound for a sifted sum.

The combinatorial part (the lower Rosser weight is a lower Moebius function on the divisors of a squarefree
product of primes below the level) follows the accepted proof of `GapTwo.Chen.lower` on the platform; the
analytic part is `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`.
-/

open MathlibNt.SieveTheory.LinearSieve BoundingSieve Finset

namespace LarsenShiftedCarmichael.P246pRosser

private theorem sum_divisors_eq_sum_powerset {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

private theorem adm_insert_min_of_even {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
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
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) = s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem adm_of_insert_min {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) = s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_lt {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) : (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s := Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero (by
            intro h0
            have := hqmin p hp
            rw [h0] at this
            exact hqprime.ne_zero (Nat.le_zero.mp this)))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

private theorem setWeight_pair_nonpos {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 := Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase : s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins : (insert q s).prod id < D ∧ LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_lt hqs hqprime hqD hqmin hbase.2 heven,
          adm_insert_min_of_even hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [if_pos hbase, if_pos hins, if_pos heven, if_neg hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [if_neg hbase]
      split <;> norm_num
  · have hback : (insert q s).prod id < D ∧ LowerRosserAdmissibleSet D (insert q s) →
        s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, adm_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase : s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [if_pos hbase, if_neg heven]
      split_ifs <;> norm_num
    · have hins : ¬((insert q s).prod id < D ∧ LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [if_neg hbase, if_neg hins]
      norm_num

private theorem sum_setWeight_nonpos {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply setWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

private theorem weight_prod_eq {P D : ℕ} (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  by_cases hc : s.prod id < D ∧ LowerRosserAdmissibleSet D s
  · rw [if_pos ⟨hdiv, hc⟩, if_pos hc]
  · rw [if_neg (fun h => hc h.2), if_neg hc]

/-- The lower Rosser weight is a lower Moebius function on the divisors of `P`. -/
private theorem certificate {P D : ℕ} (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerMoebiusOn P (lowerRosserWeight P D) := by
  intro n hn
  have hnSq : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [sum_divisors_eq_sum_powerset hnSq]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.primeFactors_one, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split_ifs <;> norm_num
  · rw [if_neg hn1]
    have hnF : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSq.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors := Nat.primeFactors_mono hn hP.ne_zero
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact weight_prod_eq hP ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_setWeight_nonpos hnF (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))

/-- A lower Moebius function gives a lower bound for the sifted sum. -/
private theorem sifted_ge (s : BoundingSieve) (mu : ℕ → ℝ) (h : IsLowerMoebiusOn s.prodPrimes mu) :
    ∑ d ∈ s.prodPrimes.divisors, mu d * s.multSum d ≤ s.siftedSum := by
  calc ∑ d ∈ s.prodPrimes.divisors, mu d * s.multSum d
      = ∑ n ∈ s.support, ∑ d ∈ s.prodPrimes.divisors,
          if d ∣ n then s.weights n * mu d else 0 := by
        rw [sum_comm]
        simp_rw [multSum, ← sum_filter, mul_sum, mul_comm]
    _ = ∑ n ∈ s.support, s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, mu d := by
        apply sum_congr rfl
        intro n _
        rw [← sum_filter, mul_sum, ← Nat.divisors_filter_dvd_of_dvd
          (BoundingSieve.prodPrimes_ne_zero (s := s)) (Nat.gcd_dvd_left s.prodPrimes n)]
        apply sum_congr _ (fun _ _ => rfl)
        ext d
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        tauto
    _ ≤ s.siftedSum := by
        rw [siftedSum_eq_sum_support_mul_ite]
        gcongr with n
        exact h (Nat.gcd s.prodPrimes n) (Nat.gcd_dvd_left _ _)

private theorem weight_abs_le (P D d : ℕ) : |lowerRosserWeight P D d| ≤ 1 := by
  unfold lowerRosserWeight
  split_ifs <;> norm_num

private theorem weight_eq_zero {P D d : ℕ} (h : ¬ d < D) : lowerRosserWeight P D d = 0 := by
  unfold lowerRosserWeight
  rw [if_neg]
  tauto

end LarsenShiftedCarmichael.P246pRosser

open LarsenShiftedCarmichael.P246pRosser

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_rosser :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve) (K : ℝ), 0 ≤ S.totalMass →
      2 ≤ K → MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K →
      ∀ (D : ℕ) (z : ℝ), 2 ≤ D → 1 < z →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      2 ≤ Real.log D / Real.log z → (Real.log D / Real.log z) ^ 13 ≤ Real.log D →
      Real.exp 1 ≤ Real.log D →
      S.totalMass * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f
              (Real.log D / Real.log z) -
            A * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ))) -
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d| ≤ S.siftedSum := by
  obtain ⟨A, hA, h⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  refine ⟨A, hA, fun S K hX hK hloc D z hD hz hpz ht ht13 he => ?_⟩
  have hmain := h S K hK hloc D z hD hz hpz ht ht13 he
  -- primes of `P` lie below the level
  have hzD : z ≤ (D : ℝ) := by
    have hlogz : 0 < Real.log z := Real.log_pos hz
    have h2 : 2 * Real.log z ≤ Real.log D := by
      rw [le_div_iff₀ hlogz] at ht; linarith
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have : Real.log z ≤ Real.log D := by linarith
    exact (Real.log_le_log_iff (by linarith) hD0).1 this
  have hPD : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    have := lt_of_lt_of_le (hpz p hp) hzD
    exact_mod_cast this
  have hcert := certificate (D := D) S.prodPrimes_squarefree hPD
  have hsift := sifted_ge S _ hcert
  set mu := lowerRosserWeight S.prodPrimes D with hmu
  have hsplit : ∑ d ∈ S.prodPrimes.divisors, mu d * S.multSum d =
      S.totalMass * S.mainSum mu + ∑ d ∈ S.prodPrimes.divisors, mu d * S.rem d := by
    rw [mainSum, mul_sum, ← sum_add_distrib]
    congr with d
    rw [rem]
    ring
  have herr : -(∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d|) ≤
      ∑ d ∈ S.prodPrimes.divisors, mu d * S.rem d := by
    rw [sum_filter, ← sum_neg_distrib]
    apply sum_le_sum
    intro d _
    by_cases hd : d < D
    · rw [if_pos hd]
      have h1 : |mu d * S.rem d| ≤ |S.rem d| := by
        rw [abs_mul]
        have := weight_abs_le S.prodPrimes D d
        have h0 : 0 ≤ |S.rem d| := abs_nonneg _
        nlinarith
      have := neg_abs_le (mu d * S.rem d)
      linarith
    · rw [if_neg hd, hmu, weight_eq_zero hd]
      simp
  have hXm : S.totalMass * (AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
      (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f
          (Real.log D / Real.log z) -
        A * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ)))) ≤
      S.totalMass * S.mainSum mu := mul_le_mul_of_nonneg_left hmain hX
  rw [← mul_assoc] at hXm
  linarith
