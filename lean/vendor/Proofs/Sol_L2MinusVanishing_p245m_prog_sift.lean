/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245m_prog_sift`, Prove2Me theorem d8116c2e-3b7e-549c-9a32-5ecd8b4cb3aa
  https://prove2.me/theorems/d8116c2e-3b7e-549c-9a32-5ecd8b4cb3aa
Submission 3cda4c09-a445-4dcd-866e-252bd9987ed9 by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC.
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245m_prog_sift`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_SelbergSieve_selberg_bound_simple

open ArithmeticFunction Finset

namespace P245M41

/-- The Selberg sieve of the integers `n ∈ [1, ⌊Y⌋]`, `n ≡ b (mod q)`, by the primes of `Q` (prime to `q`),
weights 1, `ν(p) = 1/p`, total mass `Y / q`. -/
private noncomputable def mkSieve (Y : ℝ) (q b : ℕ) (y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    SelbergSieve where
  support := (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q])
  prodPrimes := ∏ p ∈ Q, p
  prodPrimes_squarefree := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hpq)
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := Y / q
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

/-- Number of `n ∈ [1, N]` in a residue class modulo `m` is within `1` of `N / m`. -/
private lemma count_ap (m v N : ℕ) (hm : 0 < m) :
    |(((Finset.Icc 1 N).filter (fun n : ℕ => n ≡ v [MOD m])).card : ℝ) - (N : ℝ) / m| < 1 := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  have h := Nat.Ioc_filter_modEq_card 0 N hm v
  simp only [Nat.cast_zero, zero_sub] at h
  have hq : (0 : ℚ) < m := by exact_mod_cast hm
  have hF1 := Int.floor_le (((N : ℚ) - v) / m)
  have hF2 := Int.lt_floor_add_one (((N : ℚ) - v) / m)
  have hG1 := Int.floor_le (-(v : ℚ) / m)
  have hG2 := Int.lt_floor_add_one (-(v : ℚ) / m)
  have e : ((N : ℚ) - v) / m - (-(v : ℚ)) / m = (N : ℚ) / m := by
    field_simp; ring
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = ⌊((N : ℚ) - v) / m⌋ - ⌊-(v : ℚ) / m⌋ := ⟨_, rfl⟩
  rw [← hF] at h
  have hFl : (N : ℚ) / m - 1 < (F : ℚ) := by
    rw [hF]; push_cast; linarith
  have hFu : (F : ℚ) < (N : ℚ) / m + 1 := by
    rw [hF]; push_cast; linarith
  have hN0 : (0 : ℚ) ≤ (N : ℚ) / m := by positivity
  have key : |((((Finset.Ioc 0 N).filter (fun n : ℕ => n ≡ v [MOD m])).card : ℕ) : ℚ) - (N : ℚ) / m| < 1 := by
    have hcq : ((((Finset.Ioc 0 N).filter (fun n : ℕ => n ≡ v [MOD m])).card : ℕ) : ℚ) = ((max F 0 : ℤ) : ℚ) := by
      rw [← h]; push_cast; rfl
    rw [hcq]
    rcases le_total F 0 with hl | hl
    · rw [max_eq_right hl]; push_cast
      have : (F : ℚ) ≤ 0 := by exact_mod_cast hl
      rw [abs_lt]; constructor <;> linarith
    · rw [max_eq_left hl]
      rw [abs_lt]; constructor <;> linarith
  rw [abs_lt] at key
  rw [abs_lt]
  have k1 : (((-1 : ℚ)) : ℝ) < (((((Finset.Ioc 0 N).filter (fun n : ℕ => n ≡ v [MOD m])).card : ℕ) : ℚ) - (N : ℚ) / m : ℚ) :=
    Rat.cast_lt.2 key.1
  have k2 : (((((Finset.Ioc 0 N).filter (fun n : ℕ => n ≡ v [MOD m])).card : ℕ) : ℚ) - (N : ℚ) / m : ℚ) < ((1 : ℚ) : ℝ) :=
    Rat.cast_lt.2 key.2
  push_cast at k1 k2
  exact ⟨k1, k2⟩

private lemma crt_filter (q d b : ℕ) (hqd : Nat.Coprime q d) :
    ∃ c : ℕ, ∀ n : ℕ, (n ≡ b [MOD q] ∧ d ∣ n) ↔ n ≡ c [MOD q * d] := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hqd b 0
  refine ⟨c, fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hqd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hc1.symm, (Nat.modEq_zero_iff_dvd.2 h2).trans hc2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hc1, Nat.modEq_zero_iff_dvd.1 (h2.trans hc2)⟩

section
variable (Y : ℝ) (q b : ℕ) (y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
include hy hQ

private lemma mk_sifted :
    (mkSieve Y q b y hy Q hQ).toBoundingSieve.siftedSum =
      (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) := by
  classical
  have h1 : (mkSieve Y q b y hy Q hQ).toBoundingSieve.siftedSum =
      ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q]),
        if Nat.Coprime (∏ p ∈ Q, p) n then (1 : ℝ) else 0 := rfl
  rw [h1, Finset.sum_boole, Finset.filter_filter]
  congr 1
  exact congrArg Finset.card (Finset.filter_congr fun n _ => by
    rw [Nat.coprime_prod_left_iff]
    refine and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [(hQ p hp).coprime_iff_not_dvd])

private lemma nu_apply (d : ℕ) (hd : d ≠ 0) :
    (mkSieve Y q b y hy Q hQ).toBoundingSieve.nu d = ∏ p ∈ d.primeFactors, (1 : ℝ) / p := by
  simp only [mkSieve]
  exact ArithmeticFunction.prodPrimeFactors_apply hd

private lemma nu_sqfree (d : ℕ) (hd : Squarefree d) :
    (mkSieve Y q b y hy Q hQ).toBoundingSieve.nu d = 1 / (d : ℝ) := by
  rw [nu_apply Y q b y hy Q hQ d hd.ne_zero, Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  push_cast; rfl

private lemma rem_le (hq : 1 ≤ q) (hQq : ∀ p ∈ Q, ¬ p ∣ q) (hY : 0 ≤ Y) (d : ℕ)
    (hd : d ∈ (mkSieve Y q b y hy Q hQ).prodPrimes.divisors) :
    |(mkSieve Y q b y hy Q hQ).toBoundingSieve.rem d| ≤ 2 := by
  classical
  have hdP : d ∣ ∏ p ∈ Q, p := (Nat.mem_divisors.1 hd).1
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdP (mkSieve Y q b y hy Q hQ).prodPrimes_squarefree
  have hd0 : 0 < d := hsq.ne_zero.bot_lt
  have hcop : Nat.Coprime q d := by
    have : Nat.Coprime (∏ p ∈ Q, p) q := by
      rw [Nat.coprime_prod_left_iff]
      intro p hp
      exact (hQ p hp).coprime_iff_not_dvd.2 (hQq p hp)
    exact (Nat.Coprime.coprime_dvd_left hdP this).symm
  obtain ⟨c, hc⟩ := crt_filter q d b hcop
  unfold BoundingSieve.rem BoundingSieve.multSum
  rw [nu_sqfree Y q b y hy Q hQ d hsq]
  simp only [mkSieve, Finset.sum_boole]
  have hset : (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q])).filter (fun n : ℕ => d ∣ n)) =
      (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ c [MOD q * d]) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun n _ => hc n
  rw [hset]
  have hcnt := count_ap (q * d) c ⌊Y⌋₊ (Nat.mul_pos hq hd0)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hm : (0 : ℝ) < ((q * d : ℕ) : ℝ) := by push_cast; positivity
  have hY1 := Nat.floor_le hY
  have hY2 := Nat.lt_floor_add_one Y
  have e : 1 / (d : ℝ) * (Y / q) = Y / ((q * d : ℕ) : ℝ) := by push_cast; field_simp
  rw [e]
  rw [abs_lt] at hcnt
  have h1 : (⌊Y⌋₊ : ℝ) / ((q * d : ℕ) : ℝ) ≤ Y / ((q * d : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hY1 hm.le
  have h2 : Y / ((q * d : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) / ((q * d : ℕ) : ℝ) + 1 := by
    rw [div_add_one hm.ne']
    apply div_le_div_of_nonneg_right _ hm.le
    have : (1 : ℝ) ≤ ((q * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq hd0
    linarith
  rw [abs_le]
  constructor <;> linarith [hcnt.1, hcnt.2]

private lemma g_apply (l : ℕ) (hl : l ∣ ∏ p ∈ Q, p) :
    SelbergSieve.selbergTerms (mkSieve Y q b y hy Q hQ).toBoundingSieve l =
      ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
  have hsq : Squarefree l :=
    Squarefree.squarefree_of_dvd hl (mkSieve Y q b y hy Q hQ).prodPrimes_squarefree
  unfold SelbergSieve.selbergTerms
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply hsq.ne_zero,
    nu_apply Y q b y hy Q hQ l hsq.ne_zero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  rw [nu_apply Y q b y hy Q hQ p hpp.ne_zero, hpp.primeFactors, Finset.prod_singleton]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  have : 1 - 1 / (p : ℝ) ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_comm, div_eq_one_iff_eq] at h <;> [linarith; linarith]
  field_simp

private lemma sift_bound (hq : 1 ≤ q) (hQq : ∀ p ∈ Q, ¬ p ∣ q) (hY : 0 ≤ Y) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      (Y / q) / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        2 * ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 := by
  have h := SelbergSieve.selberg_bound_simple (mkSieve Y q b y hy Q hQ)
  rw [mk_sifted Y q b y hy Q hQ] at h
  have hS : SelbergSieve.selbergBoundingSum (mkSieve Y q b y hy Q hQ) =
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
    unfold SelbergSieve.selbergBoundingSum
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlev : (mkSieve Y q b y hy Q hQ).level = y := rfl
    rw [hlev]
    split_ifs
    · exact g_apply Y q b y hy Q hQ l (Nat.mem_divisors.1 hl).1
    · rfl
  have hlev : (mkSieve Y q b y hy Q hQ).level = y := rfl
  have hmass : (mkSieve Y q b y hy Q hQ).totalMass = Y / q := rfl
  have hP : (mkSieve Y q b y hy Q hQ).prodPrimes = ∏ p ∈ Q, p := rfl
  rw [hS, hlev, hmass, hP] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun d hd => ?_)
  have hrem := rem_le Y q b y hy Q hQ hq hQq hY d (by rwa [hP])
  split_ifs
  · have hω : ArithmeticFunction.cardDistinctFactors d = d.primeFactors.card := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
    rw [hω]
    calc (3 : ℝ) ^ d.primeFactors.card * |BoundingSieve.rem d| ≤
        (3 : ℝ) ^ d.primeFactors.card * 2 :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = _ := mul_comm _ _
  · simp

end

end P245M41

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245m_prog_sift (Y : ℝ) (q b : ℕ) (hq : 1 ≤ q) (y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q) (hY : 0 ≤ Y) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      (Y / q) / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        2 * ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 :=
  P245M41.sift_bound Y q b y hy Q (fun p hp => (hQ p hp).1) hq (fun p hp => (hQ p hp).2) hY
