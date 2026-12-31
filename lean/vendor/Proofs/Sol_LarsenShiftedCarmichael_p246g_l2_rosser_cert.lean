/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246g_l2_rosser_cert`, Prove2Me theorem 71c2e225-0c17-5f1d-b5f0-3a1e21977489
  https://prove2.me/theorems/71c2e225-0c17-5f1d-b5f0-3a1e21977489
Submission b4ad2495-162b-4872-a71e-c0c04c01508b by vincentmele,
  submitted 2026-12-29 17:46 UTC, accepted 2026-12-29 17:46 UTC.
Statement by vincentmele, published 2026-12-29 17:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_rosser_cert`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights


namespace L2Aux

open MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- Inserting a prime smaller than every element keeps an even-sized admissible set admissible. -/
private lemma adm_insert_min {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  rcases Finset.mem_insert.mp hp with rfl | hps
  · have hf : (insert p s).filter (fun r => p ≤ r) = insert p s :=
      Finset.filter_eq_self.mpr fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact le_rfl
        · exact hqmin r hr
    rw [hf, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact absurd heven hcard
  · have hpq : ¬ p ≤ q := fun h => hqs (le_antisymm h (hqmin p hps) ▸ hps)
    have hf : (insert q s).filter (fun r => p ≤ r) = s.filter (fun r => p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hf] at hcard ⊢
    exact hs p hps hcard

/-- Removing the smallest element keeps a set admissible. -/
private lemma adm_of_insert_min {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) : LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬ p ≤ q := fun h => hqs (le_antisymm h (hqmin p hp) ▸ hp)
  have hf : (insert q s).filter (fun r => p ≤ r) = s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hf] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private lemma prod_insert_lt {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hq : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hqD
  · set p := s.min' hne with hp
    have hps : p ∈ s := Finset.min'_mem s hne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr => Finset.min'_le s r hr
    have hf : s.filter (fun r => p ≤ r) = s := Finset.filter_eq_self.mpr hpmin
    have h := hs p hps (by rw [hf]; exact heven)
    rw [hf] at h
    have hqp : q ≤ p := hqmin p hps
    have hq1 : 1 ≤ q := hq.one_lt.le
    have : q ≤ p ^ 2 := by nlinarith
    rw [Finset.prod_insert hqs]
    calc q * s.prod id ≤ p ^ 2 * s.prod id := Nat.mul_le_mul_right _ this
      _ = s.prod id * p ^ 2 := by ring
      _ < D := h

private lemma pair_nonpos {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hq : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 := Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬ Even (insert q s).card := by rw [hcard, Nat.even_add_one]; exact not_not.mpr heven
    by_cases hb : s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hi : (insert q s).prod id < D ∧ LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_lt hqs hq hqD hqmin hb.2 heven, adm_insert_min hqs hqmin hb.2 heven⟩
      unfold lowerRosserSetWeight
      rw [if_pos hb, if_pos hi, if_pos heven, if_neg hodd]; norm_num
    · unfold lowerRosserSetWeight
      rw [if_neg hb]
      split_ifs <;> norm_num
  · have hev' : Even (insert q s).card := by rw [hcard, Nat.even_add_one]; exact heven
    by_cases hb : s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [if_pos hb, if_neg heven]
      split_ifs <;> norm_num
    · have hi : ¬ ((insert q s).prod id < D ∧ LowerRosserAdmissibleSet D (insert q s)) := by
        rintro ⟨h1, h2⟩
        refine hb ⟨lt_of_le_of_lt ?_ h1, adm_of_insert_min hqs hqmin h2⟩
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left _ hq.pos
      unfold lowerRosserSetWeight
      rw [if_neg hb, if_neg hi]; norm_num

private lemma sum_setWeight_nonpos {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hpr : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  set q := S.min' hS with hq
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ S.erase q := by simp
  have hST : insert q (S.erase q) = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsT : s ⊆ S.erase q := Finset.mem_powerset.mp hs
  refine pair_nonpos (fun h => hqT (hsT h)) (hpr q hqS) (hD q hqS) ?_
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsT hp))

private lemma weight_prod {P D : ℕ} (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hpr
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

end L2Aux

open L2Aux Filter
open MathlibNt.SieveTheory.LinearSieve

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_rosser_cert (P D : ℕ) (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D) :
    MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn P
      (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P D) := by
  intro n hn
  have hnsq : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  have hsub : n.primeFactors ⊆ P.primeFactors := Nat.primeFactors_mono hn hP.ne_zero
  have hsum : ∑ d ∈ n.divisors, lowerRosserWeight P D d =
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) := by
    simpa only [Nat.divisors_filter_squarefree_of_squarefree hnsq, Nat.factors_eq,
      List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
      (Nat.sum_divisors_filter_squarefree (f := lowerRosserWeight P D) hnsq.ne_zero)
  rw [hsum]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.primeFactors_one, Finset.powerset_empty, Finset.sum_singleton,
      Finset.prod_empty, if_true]
    unfold lowerRosserWeight
    split_ifs <;> norm_num
  · rw [if_neg hn1]
    have hne : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rcases Nat.primeFactors_eq_empty.mp h with h0 | h1
      · exact hnsq.ne_zero h0
      · exact hn1 h1
    calc ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id)
        = ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
          apply Finset.sum_congr rfl
          intro s hs
          exact weight_prod hP ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_setWeight_nonpos hne (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => hD p (hsub hp))
