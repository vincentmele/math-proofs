/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_sift`, Prove2Me theorem 48a9433c-c2df-5a0a-a798-fe6636faef35
  https://prove2.me/theorems/48a9433c-c2df-5a0a-a798-fe6636faef35
Submission c77fecb9-0e3b-4429-82b9-57aebfa0b6fe by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_sift`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_SelbergSieve_selberg_bound_simple

open ArithmeticFunction Finset L2MinusVanishing

namespace P245Ek2

private noncomputable def mkSieve (A : Multiset ℤ) (ω : ℕ → ℝ) (X y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ω p ∧ ω p < p) : SelbergSieve where
  support := (A.map Int.natAbs).toFinset
  prodPrimes := ∏ p ∈ Q, p
  prodPrimes_squarefree := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).1.squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).2 hpq)
  weights := fun n => (((A.map Int.natAbs).count n : ℕ) : ℝ)
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := X
  nu := ArithmeticFunction.prodPrimeFactors (fun p : ℕ => ω p / p)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hpd
    have hpQ : p ∈ Q := by
      have := (Prime.dvd_finset_prod_iff hp.prime _).1 hpd
      obtain ⟨q, hq, hpq⟩ := this
      have := (Nat.prime_dvd_prime_iff_eq hp (hQ q hq).1).1 hpq
      rwa [this]
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
    have h := (hQ p hpQ).2.1
    have := hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp hpd
    have hpQ : p ∈ Q := by
      have := (Prime.dvd_finset_prod_iff hp.prime _).1 hpd
      obtain ⟨q, hq, hpq⟩ := this
      have := (Nat.prime_dvd_prime_iff_eq hp (hQ q hq).1).1 hpq
      rwa [this]
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
    have h := (hQ p hpQ).2.2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [div_lt_one hp0]
    exact h
  level := y
  one_le_level := hy

private lemma card_filter_sum (A : Multiset ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ((A.filter P).card : ℝ) = (A.map (fun a => if P a then (1 : ℝ) else 0)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases h : P a
    · simp [h]; ring
    · simp [h]

private lemma sum_count (A : Multiset ℤ) (g : ℕ → ℝ) :
    ∑ n ∈ (A.map Int.natAbs).toFinset, (((A.map Int.natAbs).count n : ℕ) : ℝ) * g n =
      (A.map (fun a => g a.natAbs)).sum := by
  have := Finset.sum_multiset_map_count (A.map Int.natAbs) g
  rw [Multiset.map_map] at this
  rw [Function.comp_def] at this
  rw [this]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [nsmul_eq_mul]

section
variable (A : Multiset ℤ) (ω : ℕ → ℝ) (X y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
  (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ω p ∧ ω p < p)
include hy hQ

private lemma mk_sifted :
    (mkSieve A ω X y hy Q hQ).toBoundingSieve.siftedSum =
      ((A.filter (fun a : ℤ => ∀ p ∈ Q, ¬ (p : ℤ) ∣ a)).card : ℝ) := by
  have h1 : (mkSieve A ω X y hy Q hQ).toBoundingSieve.siftedSum =
      ∑ n ∈ (A.map Int.natAbs).toFinset,
        (((A.map Int.natAbs).count n : ℕ) : ℝ) *
          (if Nat.Coprime (mkSieve A ω X y hy Q hQ).prodPrimes n then (1 : ℝ) else 0) := by
    unfold BoundingSieve.siftedSum
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : Nat.Coprime (mkSieve A ω X y hy Q hQ).prodPrimes n
    · rw [if_pos hc, if_pos hc, mul_one]; rfl
    · rw [if_neg hc, if_neg hc, mul_zero]
  rw [h1, sum_count, card_filter_sum]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  have : Nat.Coprime (mkSieve A ω X y hy Q hQ).prodPrimes a.natAbs ↔ ∀ p ∈ Q, ¬ (p : ℤ) ∣ a := by
    change Nat.Coprime (∏ p ∈ Q, p) a.natAbs ↔ _
    rw [Nat.coprime_prod_left_iff]
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [(hQ p hp).1.coprime_iff_not_dvd, Int.natCast_dvd]
  by_cases hc : ∀ p ∈ Q, ¬ (p : ℤ) ∣ a
  · rw [if_pos (this.2 hc), if_pos hc]
  · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]

private lemma mk_mult (d : ℕ) :
    (mkSieve A ω X y hy Q hQ).toBoundingSieve.multSum d = (multCount A d : ℝ) := by
  open Classical in
  unfold BoundingSieve.multSum multCount
  have h1 : (∑ n ∈ (mkSieve A ω X y hy Q hQ).toBoundingSieve.support,
      if d ∣ n then (mkSieve A ω X y hy Q hQ).toBoundingSieve.weights n else 0) =
      ∑ n ∈ (A.map Int.natAbs).toFinset,
        (((A.map Int.natAbs).count n : ℕ) : ℝ) * (if d ∣ n then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : d ∣ n
    · rw [if_pos hc, if_pos hc, mul_one]; rfl
    · rw [if_neg hc, if_neg hc, mul_zero]
  rw [h1, sum_count, card_filter_sum]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Int.natCast_dvd]

private lemma mk_nu (d : ℕ) (hd : d ≠ 0) :
    (mkSieve A ω X y hy Q hQ).toBoundingSieve.nu d = ∏ p ∈ d.primeFactors, ω p / (p : ℝ) := by
  simp only [mkSieve]
  exact ArithmeticFunction.prodPrimeFactors_apply hd

private lemma mk_rem (d : ℕ) (hd : d ∈ (mkSieve A ω X y hy Q hQ).prodPrimes.divisors) :
    (mkSieve A ω X y hy Q hQ).toBoundingSieve.rem d = sieveRem A ω X d := by
  have hdP : d ∣ ∏ p ∈ Q, p := (Nat.mem_divisors.1 hd).1
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdP (mkSieve A ω X y hy Q hQ).prodPrimes_squarefree
  have hd0 : 0 < d := hsq.ne_zero.bot_lt
  unfold BoundingSieve.rem sieveRem
  rw [mk_mult A ω X y hy Q hQ, mk_nu A ω X y hy Q hQ d hsq.ne_zero]
  have : (∏ p ∈ d.primeFactors, ω p / (p : ℝ)) = omegaSq ω d / d := by
    unfold omegaSq
    rw [Finset.prod_div_distrib]
    congr 1
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast; rfl
  rw [this]
  rfl

private lemma mk_g (l : ℕ) (hl : l ∣ ∏ p ∈ Q, p) :
    SelbergSieve.selbergTerms (mkSieve A ω X y hy Q hQ).toBoundingSieve l =
      ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) := by
  have hsq : Squarefree l :=
    Squarefree.squarefree_of_dvd hl (mkSieve A ω X y hy Q hQ).prodPrimes_squarefree
  unfold SelbergSieve.selbergTerms
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply hsq.ne_zero,
    mk_nu A ω X y hy Q hQ l hsq.ne_zero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpQ : p ∈ Q := by
    have hpd : p ∣ ∏ p ∈ Q, p := (Nat.dvd_of_mem_primeFactors hp).trans hl
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).1 hpd
    have := (Nat.prime_dvd_prime_iff_eq hpp (hQ q hq).1).1 hpq
    rwa [this]
  obtain ⟨_, h0, h1⟩ := hQ p hpQ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hp1 : 0 < (p : ℝ) - ω p := by linarith
  rw [mk_nu A ω X y hy Q hQ p hpp.ne_zero, hpp.primeFactors, Finset.prod_singleton]
  have : 1 - ω p / (p : ℝ) ≠ 0 := by
    have : 0 < 1 - ω p / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp0]; exact h1
    exact this.ne'
  field_simp

end

private lemma sift_bound (A : Multiset ℤ) (ω : ℕ → ℝ) (X y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ω p ∧ ω p < p) :
    ((A.filter (fun a : ℤ => ∀ p ∈ Q, ¬ (p : ℤ) ∣ a)).card : ℝ) ≤
      X / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors,
          if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0 := by
  have h := SelbergSieve.selberg_bound_simple (mkSieve A ω X y hy Q hQ)
  rw [mk_sifted A ω X y hy Q hQ] at h
  have hS : SelbergSieve.selbergBoundingSum (mkSieve A ω X y hy Q hQ) =
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0 := by
    unfold SelbergSieve.selbergBoundingSum
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlev : (mkSieve A ω X y hy Q hQ).level = y := rfl
    rw [hlev]
    split_ifs
    · exact mk_g A ω X y hy Q hQ l (Nat.mem_divisors.1 hl).1
    · rfl
  have hlev : (mkSieve A ω X y hy Q hQ).level = y := rfl
  have hmass : (mkSieve A ω X y hy Q hQ).totalMass = X := rfl
  have hP : (mkSieve A ω X y hy Q hQ).prodPrimes = ∏ p ∈ Q, p := rfl
  rw [hS, hlev, hmass, hP] at h
  refine h.trans (add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun d hd => ?_)))
  have hrem := mk_rem A ω X y hy Q hQ d (by rwa [hP])
  have hω : ArithmeticFunction.cardDistinctFactors d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
  rw [hω, hrem]

end P245Ek2

open P245Ek2 in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_sift (A : Multiset ℤ) (ω : ℕ → ℝ) (X y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ω p ∧ ω p < p) :
    ((A.filter (fun a : ℤ => ∀ p ∈ Q, ¬ (p : ℤ) ∣ a)).card : ℝ) ≤
      X / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors,
          if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0 :=
  sift_bound A ω X y hy Q hQ
