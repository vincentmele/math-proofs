/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246h_rosser_cert_half`, Prove2Me theorem cb903757-fd5c-509e-bf40-967ee3e7bde9
  https://prove2.me/theorems/cb903757-fd5c-509e-bf40-967ee3e7bde9
Submission eb69a218-5bf0-4776-8284-37b5841fb04c by vincentmele,
  submitted 2026-12-29 19:02 UTC, accepted 2026-12-29 19:03 UTC.
Statement by vincentmele, published 2026-12-29 19:01 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246h_rosser_cert_half`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P246hRosser

open scoped Classical

/-- The β = 1 lower test on a finite set (positions counted from the top). -/
private def admN (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even (s.filter (fun q => p ≤ q)).card → (s.filter (fun q => p ≤ q)).prod id * p < D

/-- The weight of a set of primes. -/
private noncomputable def setW (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ admN D s then (-1 : ℝ) ^ s.card else 0

private lemma adm_insert_min {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : admN D s) (heven : Even s.card) : admN D (insert q s) := by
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

private lemma adm_of_insert_min {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : admN D (insert q s)) : admN D s := by
  intro p hp hcard
  have hpq : ¬ p ≤ q := fun h => hqs (le_antisymm h (hqmin p hp) ▸ hp)
  have hf : (insert q s).filter (fun r => p ≤ r) = s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hf] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private lemma prod_insert_lt {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : admN D s) (heven : Even s.card) :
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
    rw [Finset.prod_insert hqs]
    calc q * s.prod id ≤ p * s.prod id := Nat.mul_le_mul_right _ hqp
      _ = s.prod id * p := by ring
      _ < D := h

private lemma pair_nonpos {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hq : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    setW D s + setW D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 := Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬ Even (insert q s).card := by rw [hcard, Nat.even_add_one]; exact not_not.mpr heven
    by_cases hb : s.prod id < D ∧ admN D s
    · have hi : (insert q s).prod id < D ∧ admN D (insert q s) :=
        ⟨prod_insert_lt hqs hqD hqmin hb.2 heven, adm_insert_min hqs hqmin hb.2 heven⟩
      unfold setW
      rw [if_pos hb, if_pos hi, hcard, pow_succ, Even.neg_one_pow heven]; norm_num
    · unfold setW
      rw [if_neg hb]
      split_ifs <;> simp [hcard, pow_succ, Even.neg_one_pow heven]
  · have hev' : Even (insert q s).card := by rw [hcard, Nat.even_add_one]; exact heven
    have hodd : Odd s.card := Nat.not_even_iff_odd.mp heven
    by_cases hb : s.prod id < D ∧ admN D s
    · unfold setW
      rw [if_pos hb, Odd.neg_one_pow hodd]
      split_ifs <;> simp [Even.neg_one_pow hev']
    · have hi : ¬ ((insert q s).prod id < D ∧ admN D (insert q s)) := by
        rintro ⟨h1, h2⟩
        refine hb ⟨lt_of_le_of_lt ?_ h1, adm_of_insert_min hqs hqmin h2⟩
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left _ hq.pos
      unfold setW
      rw [if_neg hb, if_neg hi]; norm_num

private lemma sum_setW_nonpos {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hpr : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, setW D s ≤ 0 := by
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

private lemma sum_divisors_eq_powerset {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

private lemma wt_prod {P D : ℕ} (hP : Squarefree P) {s : Finset ℕ} (hs : s ⊆ P.primeFactors) :
    (if s.prod id ∈ P.divisors ∧ s.prod id < D ∧
          ∀ p ∈ (s.prod id).primeFactors,
            Even ((s.prod id).primeFactors.filter (fun q => p ≤ q)).card →
            ((s.prod id).primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ (s.prod id).primeFactors.card else 0) = setW D s := by
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using Finset.prod_dvd_prod_of_subset s P.primeFactors id hs
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hpr
  rw [hpf]
  unfold setW
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
  · exact absurd ⟨hdiv, h2.1, h2.2⟩ h1
  · rfl

end P246hRosser

open P246hRosser

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246h_rosser_cert_half (P D : ℕ) (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D)
    (n : ℕ) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, (if d ∈ P.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) ≤
      if n = 1 then 1 else 0 := by
  have hnsq : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  have hsub : n.primeFactors ⊆ P.primeFactors := Nat.primeFactors_mono hn hP.ne_zero
  rw [sum_divisors_eq_powerset hnsq (fun d => if d ∈ P.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0)]
  rw [Finset.sum_congr rfl (fun s hs => wt_prod (D := D) hP ((Finset.mem_powerset.mp hs).trans hsub))]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.primeFactors_one, Finset.powerset_empty, Finset.sum_singleton, if_true]
    unfold setW
    split_ifs <;> norm_num
  · rw [if_neg hn1]
    have hne : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rcases Nat.primeFactors_eq_empty.mp h with h0 | h1
      · exact hnsq.ne_zero h0
      · exact hn1 h1
    exact sum_setW_nonpos hne (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => hD p (hsub hp))
