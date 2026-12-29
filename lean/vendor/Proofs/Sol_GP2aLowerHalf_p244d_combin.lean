/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244d_combin`, Prove2Me theorem 1f822485-0551-5021-b9b0-518b992f5664
  https://prove2.me/theorems/1f822485-0551-5021-b9b0-518b992f5664
Submission c557a278-3df3-4825-9ae6-984021546749 by vincentmele,
  submitted 2026-12-27 01:14 UTC, accepted 2026-12-27 01:18 UTC.
Statement by vincentmele, published 2026-12-27 00:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244d_combin`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace GP2aLowerHalf

/-- At most one prime above `√Y` divides a positive integer below `Y`. -/
private lemma p244d_combin_few (Y : ℝ) (hY : 0 ≤ Y) (M : ℕ) (hM0 : 0 < M) (hM : (M : ℝ) < Y)
    (p₁ p₂ : ℕ) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h₁ : Real.sqrt Y < p₁) (h₂ : Real.sqrt Y < p₂)
    (d₁ : p₁ ∣ M) (d₂ : p₂ ∣ M) : p₁ = p₂ := by
  by_contra hne
  have hco : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).2 hne
  have hdvd : p₁ * p₂ ∣ M := hco.mul_dvd_of_dvd_of_dvd d₁ d₂
  have hle : p₁ * p₂ ≤ M := Nat.le_of_dvd hM0 hdvd
  have hle' : ((p₁ * p₂ : ℕ) : ℝ) ≤ M := by exact_mod_cast hle
  push_cast at hle'
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY
  have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  nlinarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244d_combin (Y : ℝ) (hY : 16 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y)
    (Lm : ℕ) (hLm : 1 ≤ Lm) (hLmd : ∀ p ∈ P, (p - 1) ∣ Lm)
    (hLmc : ∀ r : ℕ, r.Prime → Real.sqrt Y < r → ¬ r ∣ Lm)
    (κ : ℕ) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y) (n' : ℕ)
    (hn' : n' + 2 * κ ≤ P.card) :
    ∃ (P' : Finset ℕ) (L' : ℕ), P' ⊆ P ∧ P'.card = n' ∧ (∀ j, qs j ∉ P') ∧ 1 ≤ L' ∧
      (L' : ℝ) ≤ Lm * Y ^ κ ∧ (∀ p ∈ P, (p - 1) ∣ L') ∧ (∀ j, (qs j - 1) ∣ L') ∧
      (∀ p ∈ P', Nat.Coprime p L') ∧ (∀ j, Nat.Coprime (qs j) L') := by
  classical
  have hY0 : 0 < Y := by linarith
  have hsq : Real.sqrt Y ≤ Y / 4 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hqge : ∀ j, 2 ≤ qs j := fun j => (hqp j).two_le
  have hqgt : ∀ j, Real.sqrt Y < qs j := fun j => by linarith [(hq j).1]
  -- the modulus
  set Q : ℕ := Finset.univ.lcm (fun j : Fin κ => qs j - 1) with hQ
  set L' : ℕ := Nat.lcm Lm Q with hL'
  have hQne : Q ≠ 0 := by
    rw [hQ, Ne, Finset.lcm_eq_zero_iff]
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have := hqge j
    omega
  have hL'pos : 0 < L' := Nat.lcm_pos (by omega) (Nat.pos_of_ne_zero hQne)
  have hQdvd : Q ∣ ∏ j : Fin κ, (qs j - 1) := Finset.lcm_dvd_prod _ _
  have hL'dvd : L' ∣ Lm * ∏ j : Fin κ, (qs j - 1) :=
    (Nat.lcm_dvd_mul Lm Q).trans (mul_dvd_mul_left Lm hQdvd)
  have hprodpos : 0 < ∏ j : Fin κ, (qs j - 1) :=
    Finset.prod_pos fun j _ => by have := hqge j; omega
  have hL'le : L' ≤ Lm * ∏ j : Fin κ, (qs j - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) hprodpos) hL'dvd
  have hprodR : ((∏ j : Fin κ, (qs j - 1) : ℕ) : ℝ) ≤ Y ^ κ := by
    push_cast
    calc ∏ j : Fin κ, ((qs j - 1 : ℕ) : ℝ) ≤ ∏ _j : Fin κ, Y := by
          refine Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
          have : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
          linarith [(hq j).2]
      _ = Y ^ κ := by simp
  have hL'R : (L' : ℝ) ≤ Lm * Y ^ κ := by
    calc (L' : ℝ) ≤ ((Lm * ∏ j : Fin κ, (qs j - 1) : ℕ) : ℝ) := by exact_mod_cast hL'le
      _ = Lm * ((∏ j : Fin κ, (qs j - 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ Lm * Y ^ κ := mul_le_mul_of_nonneg_left hprodR (Nat.cast_nonneg _)
  have hdvdP : ∀ p ∈ P, (p - 1) ∣ L' := fun p hp => (hLmd p hp).trans (Nat.dvd_lcm_left _ _)
  have hdvdQ : ∀ j, (qs j - 1) ∣ L' := fun j =>
    (Finset.dvd_lcm (Finset.mem_univ j)).trans (Nat.dvd_lcm_right _ _)
  -- a prime divisor of the modulus
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ L' → r ∣ Lm ∨ ∃ j, r ∣ qs j - 1 := by
    intro r hr hrL
    have h1 := hrL.trans hL'dvd
    rcases (Nat.Prime.dvd_mul hr).1 h1 with h | h
    · exact Or.inl h
    · right
      obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h
      exact ⟨j, hj⟩
  -- the primes of `P` that are removed
  let Bj : Fin κ → Finset ℕ := fun j => insert (qs j) (P.filter fun p => p ∣ qs j - 1)
  have hBj : ∀ j, (Bj j).card ≤ 2 := by
    intro j
    have h1 : (P.filter fun p => p ∣ qs j - 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      have hM0 : 0 < qs j - 1 := by have := hqge j; omega
      have hM : ((qs j - 1 : ℕ) : ℝ) < Y := by
        have : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
        linarith [(hq j).2]
      exact p244d_combin_few Y hY0.le (qs j - 1) hM0 hM a b (hP a ha.1).1 (hP b hb.1).1
        (hP a ha.1).2.1 (hP b hb.1).2.1 ha.2 hb.2
    exact (Finset.card_insert_le _ _).trans (by omega)
  set Bad : Finset ℕ := Finset.univ.biUnion Bj with hBad
  have hBadcard : Bad.card ≤ 2 * κ := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ j : Fin κ, (Bj j).card ≤ ∑ _j : Fin κ, 2 := Finset.sum_le_sum fun j _ => hBj j
      _ = 2 * κ := by simp [mul_comm]
  have hcard : n' ≤ (P \ Bad).card := by
    have := Finset.le_card_sdiff Bad P
    omega
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hcard
  have hP'P : P' ⊆ P := fun p hp => (Finset.mem_sdiff.1 (hP'sub hp)).1
  have hP'Bad : ∀ p ∈ P', p ∉ Bad := fun p hp => (Finset.mem_sdiff.1 (hP'sub hp)).2
  refine ⟨P', L', hP'P, hP'card, ?_, hL'pos, hL'R, hdvdP, hdvdQ, ?_, ?_⟩
  · intro j hj
    exact hP'Bad _ hj (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
  · intro p hp
    have hpP := hP'P hp
    have hpr := (hP p hpP).1
    rw [Nat.Prime.coprime_iff_not_dvd hpr]
    intro hdiv
    rcases hprime_dvd p hpr hdiv with h | ⟨j, hj⟩
    · exact hLmc p hpr (hP p hpP).2.1 h
    · exact hP'Bad p hp (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hpP, hj⟩)⟩)
  · intro i
    have hpr := hqp i
    rw [Nat.Prime.coprime_iff_not_dvd hpr]
    intro hdiv
    rcases hprime_dvd _ hpr hdiv with h | ⟨j, hj⟩
    · exact hLmc _ hpr (hqgt i) h
    · -- `q_i ∣ q_j - 1` is impossible
      obtain ⟨t, ht⟩ := hj
      have hjpos : 0 < qs j - 1 := by have := hqge j; omega
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0] at ht; omega
        · exact h0
      have hcast : ((qs j - 1 : ℕ) : ℝ) = (qs i : ℝ) * t := by exact_mod_cast ht
      have hqj1 : ((qs j - 1 : ℕ) : ℝ) < qs j := by
        have : (1 : ℝ) ≤ qs j := by exact_mod_cast (by have := hqge j; omega : 1 ≤ qs j)
        have h2 : ((qs j - 1 : ℕ) : ℝ) = (qs j : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := hqge j; omega)]; simp
        linarith
      have htlt : (t : ℝ) < 2 := by
        have h3 : (qs i : ℝ) * t < 2 * qs i := by
          have := (hq j).2
          have := (hq i).1
          linarith
        have hi0 : (0 : ℝ) < qs i := by have := hqge i; positivity
        by_contra hge
        push Not at hge
        nlinarith
      have ht2 : t = 1 := by
        have : t < 2 := by exact_mod_cast htlt
        omega
      rw [ht2, mul_one] at ht
      -- parity: `q_j - 1` is even, `q_i` is odd
      have hqi_odd : Odd (qs i) := by
        refine (hqp i).odd_of_ne_two ?_
        intro h2
        have : (2 : ℝ) = qs i := by exact_mod_cast h2.symm
        linarith [(hq i).1]
      have hqj_odd : Odd (qs j) := by
        refine (hqp j).odd_of_ne_two ?_
        intro h2
        have : (2 : ℝ) = qs j := by exact_mod_cast h2.symm
        linarith [(hq j).1]
      obtain ⟨a, ha⟩ := hqi_odd
      obtain ⟨b, hb⟩ := hqj_odd
      omega
