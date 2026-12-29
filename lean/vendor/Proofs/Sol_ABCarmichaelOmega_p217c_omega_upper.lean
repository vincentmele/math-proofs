/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217c_omega_upper`, Prove2Me theorem 261e5b56-d693-586f-bdbe-27c83a74b4ce
  https://prove2.me/theorems/261e5b56-d693-586f-bdbe-27c83a74b4ce
Submission 8bc2dd60-b9a0-4b49-bf08-eef417652225 by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC.
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217c_omega_upper`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

private lemma p217c_esymm_insert (x : ℕ → ℝ) {a : ℕ} {s : Finset ℕ} (h : a ∉ s) (k : ℕ) :
    ∑ T ∈ (insert a s).powersetCard (k + 1), ∏ p ∈ T, x p =
      ∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p + x a * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p := by
  classical
  rw [Finset.powersetCard_succ_insert h, Finset.sum_union]
  · rw [Finset.sum_image, Finset.mul_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun ha => h ((Finset.mem_powersetCard.1 hT).1 ha)
      rw [Finset.prod_insert haT]
    · intro T hT T' hT' hEq
      have haT : a ∉ T := fun ha => h ((Finset.mem_powersetCard.1 hT).1 ha)
      have haT' : a ∉ T' := fun ha => h ((Finset.mem_powersetCard.1 hT').1 ha)
      have := congrArg (fun U => U.erase a) hEq
      simpa [Finset.erase_insert haT, Finset.erase_insert haT'] using this
  · rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.1 hT'
    exact h ((Finset.mem_powersetCard.1 hT).1 (Finset.mem_insert_self a U))

private lemma p217c_bernoulli (S y : ℝ) (hS : 0 ≤ S) (hy : 0 ≤ y) (k : ℕ) :
    S ^ (k + 1) + (k + 1) * y * S ^ k ≤ (S + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ S ^ k := pow_nonneg hS k
    have h2 : 0 ≤ y * S ^ (k + 1) := mul_nonneg hy (pow_nonneg hS _)
    have h3 : 0 ≤ (k + 1) * y * y * S ^ k := by positivity
    calc S ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1) * y * S ^ (k + 1)
        ≤ (S + y) * (S ^ (k + 1) + (k + 1) * y * S ^ k) := by
          push_cast
          have e : (S + y) * (S ^ (k + 1) + (k + 1) * y * S ^ k)
              = S ^ (k + 1 + 1) + ((k + 1) + 1) * y * S ^ (k + 1) + (k + 1) * y * y * S ^ k := by ring
          rw [e]; linarith
      _ ≤ (S + y) * (S + y) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (S + y) ^ (k + 1 + 1) := by ring

private lemma p217c_esymm_le (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p) (s : Finset ℕ) :
    ∀ k : ℕ, (k.factorial : ℝ) * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p ≤ (∑ p ∈ s, x p) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert a s h ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [p217c_esymm_insert x h, Finset.sum_insert h]
      have e1 := ih (k + 1)
      have e0 := ih k
      have hS : 0 ≤ ∑ p ∈ s, x p := Finset.sum_nonneg (fun p _ => hx p)
      have hb := p217c_bernoulli _ (x a) hS (hx a) k
      have hfac : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hxa := hx a
      have : ((k + 1).factorial : ℝ) * (∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p +
            x a * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p)
          = ((k + 1).factorial : ℝ) * ∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p
            + (k + 1) * x a * ((k.factorial : ℝ) * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p) := by
        rw [hfac]; ring
      rw [this, add_comm (x a)]
      have hk1 : (0 : ℝ) ≤ (k + 1) * x a := by positivity
      calc _ ≤ (∑ p ∈ s, x p) ^ (k + 1) + (k + 1) * x a * (∑ p ∈ s, x p) ^ k := by
            have := mul_le_mul_of_nonneg_left e0 hk1
            linarith
        _ ≤ _ := hb

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217c_omega_upper (X : ℝ) (hX : 0 ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) * (k.factorial : ℝ) ≤
      X * (∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) ^ k := by
  classical
  set N := ⌊X⌋₊ with hN
  set P := (Finset.range (N + 1)).filter Nat.Prime with hP
  set S : Finset ℕ := (Finset.Ioc 0 N).filter (fun n => k ≤ n.primeFactors.card) with hS
  have hset : {n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card} = ↑S := by
    ext n
    simp only [Set.mem_ofPred_eq, hS, Finset.coe_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, (Nat.le_floor_iff hX).2 h1⟩, h2⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h2; omega
      · exact hn
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨(Nat.le_floor_iff hX).1 h1, h2⟩
  rw [hset, Set.ncard_coe_finset]
  -- primes of an n in S lie in P
  have hpf : ∀ n ∈ S, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hn' := Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1
    have := Nat.mem_primeFactors.1 hp
    simp only [hP, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hn'.1 this.2.1).trans hn'.2), this.1⟩
  -- double count
  have h1 : (S.card : ℝ) ≤ ∑ T ∈ P.powersetCard k, ((S.filter (fun n => T ⊆ n.primeFactors)).card : ℝ) := by
    have hle : S.card ≤ ∑ n ∈ S, (n.primeFactors.powersetCard k).card := by
      calc S.card = ∑ n ∈ S, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun n hn => by
            rw [Finset.card_powersetCard]
            exact Nat.choose_pos (Finset.mem_filter.1 hn).2)
    have heq : ∑ n ∈ S, (n.primeFactors.powersetCard k).card
        = ∑ T ∈ P.powersetCard k, (S.filter (fun n => T ⊆ n.primeFactors)).card := by
      have : ∀ n ∈ S, (n.primeFactors.powersetCard k).card
          = ∑ T ∈ P.powersetCard k, if T ⊆ n.primeFactors then 1 else 0 := by
        intro n hn
        rw [← Finset.card_filter]
        congr 1
        ext T
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans (hpf n hn), h2⟩, h1⟩
        · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.card_filter]
    exact_mod_cast hle.trans_eq heq
  have h2 : ∀ T ∈ P.powersetCard k, ((S.filter (fun n => T ⊆ n.primeFactors)).card : ℝ)
      ≤ X * ∏ p ∈ T, (1 / (p : ℝ)) := by
    intro T hT
    have hTP := (Finset.mem_powersetCard.1 hT).1
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.1 (hTP hp)).2
    have hd : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hTpr p hp).pos)
    have hsub : S.filter (fun n => T ⊆ n.primeFactors) ⊆
        (Finset.Ioc 0 N).filter (fun n => (∏ p ∈ T, p) ∣ n) := by
      intro n hn
      obtain ⟨hnS, hTn⟩ := Finset.mem_filter.1 hn
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hnS).1, ?_⟩
      exact Finset.prod_primes_dvd n (fun p hp => (hTpr p hp).prime)
        (fun p hp => (Nat.mem_primeFactors.1 (hTn hp)).2.1)
    have hc := (Finset.card_le_card hsub).trans_eq (Nat.Ioc_filter_dvd_card_eq_div N (∏ p ∈ T, p))
    have hc' : ((S.filter (fun n => T ⊆ n.primeFactors)).card : ℝ) ≤ ((N / ∏ p ∈ T, p : ℕ) : ℝ) :=
      by exact_mod_cast hc
    refine hc'.trans ((Nat.cast_div_le).trans ?_)
    have hNX : (N : ℝ) ≤ X := Nat.floor_le hX
    have hdR : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast hd
    rw [div_le_iff₀ hdR]
    have : X * (∏ p ∈ T, (1 / (p : ℝ))) * ((∏ p ∈ T, p : ℕ) : ℝ) = X := by
      rw [mul_assoc, Nat.cast_prod, ← Finset.prod_mul_distrib]
      have : ∏ p ∈ T, (1 / (p : ℝ) * (p : ℝ)) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have : (p : ℝ) ≠ 0 := by exact_mod_cast (hTpr p hp).ne_zero
        field_simp
      rw [this, mul_one]
    linarith
  calc (S.card : ℝ) * (k.factorial : ℝ)
      ≤ (∑ T ∈ P.powersetCard k, X * ∏ p ∈ T, (1 / (p : ℝ))) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (h1.trans (Finset.sum_le_sum h2)) (by positivity)
    _ = X * ((k.factorial : ℝ) * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, (1 / (p : ℝ))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ X * (∑ p ∈ P, (1 / (p : ℝ))) ^ k :=
        mul_le_mul_of_nonneg_left (p217c_esymm_le (fun p => 1 / (p : ℝ)) (fun p => by positivity) P k) hX
