/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_sift_bound`, Prove2Me theorem 2fe1d241-3f9e-5a2c-875a-41422089d028
  https://prove2.me/theorems/2fe1d241-3f9e-5a2c-875a-41422089d028
Submission adfe3861-c3d0-46b4-a36a-50f58d14b5ea by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_sift_bound`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_SelbergSieve_selberg_bound_simple

open ArithmeticFunction Finset

namespace P245E41

/-- The Selberg sieve of the integers `1..⌊x⌋` by the primes of `Q`, weights 1, `ν(p) = 1/p`. -/
private noncomputable def mkSieve (x y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) : SelbergSieve where
  support := Finset.Icc 1 ⌊x⌋₊
  prodPrimes := ∏ p ∈ Q, p
  prodPrimes_squarefree := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hpq)
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := x
  nu := ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (1 : ℝ) / p)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
    have := hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp _
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]
    linarith
  level := y
  one_le_level := hy

section
variable (x y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
include hy hQ

private lemma mk_sifted :
    (mkSieve x y hy Q hQ).toBoundingSieve.siftedSum =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) := by
  classical
  have h1 : (mkSieve x y hy Q hQ).toBoundingSieve.siftedSum =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if Nat.Coprime (∏ p ∈ Q, p) n then (1 : ℝ) else 0 := rfl
  rw [h1, Finset.sum_boole]
  congr 1
  exact congrArg Finset.card (Finset.filter_congr fun n _ => by
    rw [Nat.coprime_prod_left_iff]
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [(hQ p hp).coprime_iff_not_dvd])

private lemma nu_apply (d : ℕ) (hd : d ≠ 0) :
    (mkSieve x y hy Q hQ).toBoundingSieve.nu d = ∏ p ∈ d.primeFactors, (1 : ℝ) / p := by
  simp only [mkSieve]
  exact ArithmeticFunction.prodPrimeFactors_apply hd

private lemma nu_sqfree (d : ℕ) (hd : Squarefree d) :
    (mkSieve x y hy Q hQ).toBoundingSieve.nu d = 1 / (d : ℝ) := by
  rw [nu_apply x y hy Q hQ d hd.ne_zero, Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  push_cast; rfl

private lemma rem_le (hx : 0 ≤ x) (d : ℕ) (hd : d ∈ (mkSieve x y hy Q hQ).prodPrimes.divisors) :
    |(mkSieve x y hy Q hQ).toBoundingSieve.rem d| ≤ 1 := by
  have hdP : d ∣ ∏ p ∈ Q, p := (Nat.mem_divisors.1 hd).1
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdP (mkSieve x y hy Q hQ).prodPrimes_squarefree
  have hd0 : 0 < d := hsq.ne_zero.bot_lt
  unfold BoundingSieve.rem BoundingSieve.multSum
  rw [nu_sqfree x y hy Q hQ d hsq]
  simp only [mkSieve, Finset.sum_boole]
  have hc : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n)).card = ⌊x⌋₊ / d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    congr 1
  rw [hc]
  have hf : ((⌊x⌋₊ / d : ℕ) : ℝ) = ((⌊x / d⌋₊ : ℕ) : ℝ) := by
    rw [Nat.floor_div_natCast]
  rw [hf]
  have hxd : 0 ≤ x / d := by positivity
  have h1 := Nat.floor_le hxd
  have h2 := Nat.lt_floor_add_one (x / d)
  rw [abs_le]
  constructor
  · calc -1 ≤ -(1 : ℝ) := le_rfl
      _ ≤ (⌊x / d⌋₊ : ℝ) - 1 / (d : ℝ) * x := by
          have : 1 / (d : ℝ) * x = x / d := by ring
          rw [this]; linarith
  · have : 1 / (d : ℝ) * x = x / d := by ring
    rw [this]; linarith

private lemma g_apply (l : ℕ) (hl : l ∣ ∏ p ∈ Q, p) :
    SelbergSieve.selbergTerms (mkSieve x y hy Q hQ).toBoundingSieve l =
      ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
  have hsq : Squarefree l :=
    Squarefree.squarefree_of_dvd hl (mkSieve x y hy Q hQ).prodPrimes_squarefree
  unfold SelbergSieve.selbergTerms
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply hsq.ne_zero,
    nu_apply x y hy Q hQ l hsq.ne_zero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  rw [nu_apply x y hy Q hQ p hpp.ne_zero, hpp.primeFactors, Finset.prod_singleton]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  have : 1 - 1 / (p : ℝ) ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_comm, div_eq_one_iff_eq] at h <;> [linarith; linarith]
  field_simp

/-- The Selberg sieve bound for the integers `n ≤ x` free of the primes of `Q`. -/
private lemma sift_bound (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      x / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 := by
  have h := SelbergSieve.selberg_bound_simple (mkSieve x y hy Q hQ)
  rw [mk_sifted x y hy Q hQ] at h
  have hS : SelbergSieve.selbergBoundingSum (mkSieve x y hy Q hQ) =
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
    unfold SelbergSieve.selbergBoundingSum
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlev : (mkSieve x y hy Q hQ).level = y := rfl
    rw [hlev]
    split_ifs
    · exact g_apply x y hy Q hQ l (Nat.mem_divisors.1 hl).1
    · rfl
  have hlev : (mkSieve x y hy Q hQ).level = y := rfl
  have hmass : (mkSieve x y hy Q hQ).totalMass = x := rfl
  have hP : (mkSieve x y hy Q hQ).prodPrimes = ∏ p ∈ Q, p := rfl
  rw [hS, hlev, hmass, hP] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun d hd => ?_))
  have hrem := rem_le x y hy Q hQ hx d (by rwa [hP])
  split_ifs
  · have hω : ArithmeticFunction.cardDistinctFactors d = d.primeFactors.card := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
    rw [hω]
    calc (3 : ℝ) ^ d.primeFactors.card * |BoundingSieve.rem d| ≤
        (3 : ℝ) ^ d.primeFactors.card * 1 :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = _ := mul_one _
  · exact le_rfl

end

end P245E41

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_sift_bound (x y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      x / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 :=
  P245E41.sift_bound x y hy Q hQ hx
