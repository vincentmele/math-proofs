/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_bad`, Prove2Me theorem 23961317-99d5-50e0-b1f5-867b70879aa1
  https://prove2.me/theorems/23961317-99d5-50e0-b1f5-867b70879aa1
Submission af8f612b-0a68-40b7-92f8-5c0efa15444a by vincentmele,
  submitted 2026-12-29 18:33 UTC, accepted 2026-12-29 18:38 UTC.
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_bad`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246p_pairsieve
import Theorems.Thm_LarsenShiftedCarmichael_p246p_wprod
import Theorems.Thm_LarsenShiftedCarmichael_p246p_recipap

/-!
The primes `p ∈ [n, 2n)`, `p ≡ c (mod N)`, whose `m = (p - a)/2` has least prime factor `≥ n^{1/100}` and a
prime factor `ℓ ≡ 1 (mod 2^T)`, number at most `C₂ 2^{-T} n / (N log² n)` for large `n`, with `C₂` absolute.
Either `m = ℓ` (the dimension-two sieve on `ℓ (2ℓ + a)`, `ℓ` in a class modulo `2^T N`), or `m = ℓ k` with
`k ≥ n^{1/100}`, `ℓ ≤ n^{99/100}` (the dimension-two sieve on `k (2ℓk + a)` for each `ℓ`, summed with
`∑ 1/ℓ ≪ 2^{-T}`).
-/

open Finset Real

namespace LarsenShiftedCarmichael.P246pBad

open LarsenShiftedCarmichael

private theorem ncard_biUnion_le (L : Finset ℕ) (S : ℕ → Set ℕ) :
    (⋃ i ∈ L, S i).ncard ≤ ∑ i ∈ L, (S i).ncard := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert x L hx ih =>
    rw [Finset.set_biUnion_insert, sum_insert hx]
    calc (S x ∪ ⋃ i ∈ L, S i).ncard ≤ (S x).ncard + (⋃ i ∈ L, S i).ncard := Set.ncard_union_le _ _
      _ ≤ (S x).ncard + ∑ i ∈ L, (S i).ncard := by omega

private theorem half_eq (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    2 * (halfShift a p : ℤ) + a = p := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨k, hk⟩ := hodd
  unfold halfShift
  rcases ha with rfl | rfl
  · have : ((p : ℤ) - 1) / 2 = k := by rw [hk]; push_cast; omega
    rw [this, Int.toNat_of_nonneg (by positivity), hk]; push_cast; ring
  · have : ((p : ℤ) - -1) / 2 = k + 1 := by rw [hk]; push_cast; omega
    rw [this, Int.toNat_of_nonneg (by positivity), hk]; push_cast; ring

private theorem two_coprime (a c : ℤ) (ha : a = 1 ∨ a = -1) (N : ℕ) (hc : Int.gcd c N = 1)
    (hca : Int.gcd (c - a) N = 1) : ¬ 2 ∣ N := by
  intro h2
  have h2' : (2 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h2
  rcases Int.even_or_odd c with he | ho
  · have : 2 ∣ Int.gcd c N := Int.dvd_gcd (even_iff_two_dvd.1 he) h2'
    rw [hc] at this; norm_num at this
  · have he : Even (c - a) := by
      rcases ha with rfl | rfl
      · exact ho.sub_odd odd_one
      · exact ho.sub_odd (by decide)
    have : 2 ∣ Int.gcd (c - a) N := Int.dvd_gcd (even_iff_two_dvd.1 he) h2'
    rw [hca] at this; norm_num at this

/-- A prime factor of `m = (p - a)/2` does not divide `N`. -/
private theorem not_dvd_N (a c : ℤ) (N : ℕ) (hca : Int.gcd (c - a) N = 1) (p m ℓ : ℕ)
    (hpm : 2 * (m : ℤ) + a = p) (hpc : (p : ℤ) ≡ c [ZMOD N]) (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m) :
    ¬ ℓ ∣ N := by
  intro hℓN
  have e : (p : ℤ) - a = 2 * m := by linarith
  have h1 : (ℓ : ℤ) ∣ (p : ℤ) - a := by
    rw [e]; exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hℓm) 2
  have h2 : (ℓ : ℤ) ∣ c - p := (Int.natCast_dvd_natCast.2 hℓN).trans (Int.ModEq.dvd hpc)
  have h3 : (ℓ : ℤ) ∣ c - a := by
    have e : c - a = ((p : ℤ) - a) + (c - p) := by ring
    rw [e]; exact dvd_add h1 h2
  have h4 : ℓ ∣ Int.gcd (c - a) N := Int.dvd_gcd h3 (Int.natCast_dvd_natCast.2 hℓN)
  rw [hca] at h4
  exact hℓ.not_dvd_one h4

/-- The window sum over the prime factors of `N`. -/
private theorem sumN_le (N : ℕ) (y : ℝ) (hy : 0 ≤ y) (Y₁ : ℝ)
    (hY : ∀ y : ℝ, Y₁ ≤ y → ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 100) ≤ (p : ℝ)), (1 : ℝ) / p ≤ 7) (hyY : Y₁ ≤ y)
    (hN : ∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) :
    ∑ q ∈ N.primeFactors, (1 : ℝ) / q ≤ 7 := by
  refine le_trans ?_ (hY y hyY)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    simp only [mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor (hN q hq).2), Nat.prime_of_mem_primeFactors hq, (hN q hq).1⟩
  · intro i _ _; positivity

private theorem sum_insert_le' (s : Finset ℕ) (x : ℕ) (f : ℕ → ℝ) (hf : 0 ≤ f x) :
    ∑ q ∈ insert x s, f q ≤ f x + ∑ q ∈ s, f q := by
  classical
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx]; linarith
  · rw [sum_insert hx]

private theorem sum_E_le (E S : Finset ℕ) (hE : ∀ q ∈ E, q ∈ S) :
    ∑ q ∈ E.filter Nat.Prime, (1 : ℝ) / q ≤ ∑ q ∈ S, (1 : ℝ) / q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq; exact hE q (mem_filter.1 hq).1
  · intro i _ _; positivity

private theorem mem_E1 (T N q : ℕ) (hq : q ∈ (2 * 2 * (2 ^ T * N)).primeFactors) :
    q ∈ insert 2 N.primeFactors := by
  rw [Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, hne⟩ := hq
  have hN : N ≠ 0 := by intro h0; apply hne; rw [h0]; ring
  rw [mem_insert, Nat.mem_primeFactors]
  have e : 2 * 2 * (2 ^ T * N) = 2 ^ (T + 2) * N := by ring
  rw [e] at hqd
  rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
  · left; exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 (hqp.dvd_of_dvd_pow h)
  · right; exact ⟨hqp, h, hN⟩

private theorem mem_E2 (ℓ N q : ℕ) (hℓ : ℓ.Prime) (hq : q ∈ (2 * (2 * ℓ) * N).primeFactors) :
    q ∈ insert 2 (insert ℓ N.primeFactors) := by
  rw [Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, hne⟩ := hq
  have hN : N ≠ 0 := by intro h0; apply hne; rw [h0]; ring
  rw [mem_insert, mem_insert, Nat.mem_primeFactors]
  have e : 2 * (2 * ℓ) * N = 2 ^ 2 * (ℓ * N) := by ring
  rw [e] at hqd
  rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
  · left; exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 (hqp.dvd_of_dvd_pow h)
  · rcases (Nat.Prime.dvd_mul hqp).1 h with h' | h'
    · right; left; exact (Nat.prime_dvd_prime_iff_eq hqp hℓ).1 h'
    · right; right; exact ⟨hqp, h', hN⟩

/-- `q ∤ m p` for a prime `q < z` when `P⁻(m) ≥ z` and `p ≥ z` is prime. -/
private theorem not_dvd_mp (q m p : ℕ) (z : ℝ) (hq : q.Prime) (hqz : (q : ℝ) < z)
    (hm : z ≤ (m.minFac : ℝ)) (hp : p.Prime) (hpz : z ≤ (p : ℝ)) :
    ¬ (q : ℤ) ∣ (m : ℤ) * (p : ℤ) := by
  intro hd
  have hd' : q ∣ m * p := by exact_mod_cast hd
  rcases (Nat.Prime.dvd_mul hq).1 hd' with h | h
  · have := Nat.minFac_le_of_dvd hq.two_le h
    have : (m.minFac : ℝ) ≤ q := by exact_mod_cast this
    linarith
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 h
    subst this
    linarith

private theorem memf (a : ℤ) (ha : a = 1 ∨ a = -1) (n p : ℕ) (hn3 : (3 : ℝ) ≤ n) (hp1 : n ≤ p)
    (hp2 : p < 2 * n) (hpp : p.Prime) :
    3 ≤ p ∧ 2 * (halfShift a p : ℤ) + a = p ∧ halfShift a p ≤ n ∧ 0 < halfShift a p := by
  have hp3 : 3 ≤ p := by
    have : (3 : ℝ) ≤ p := le_trans hn3 (by exact_mod_cast hp1)
    exact_mod_cast this
  have he := half_eq a ha p hpp hp3
  refine ⟨hp3, he, ?_, ?_⟩
  · have : (p : ℤ) < 2 * n := by exact_mod_cast hp2
    have : (halfShift a p : ℤ) ≤ n := by rcases ha with rfl | rfl <;> omega
    exact_mod_cast this
  · have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have : (0 : ℤ) < halfShift a p := by rcases ha with rfl | rfl <;> omega
    exact_mod_cast this

/-- The bound for one prime `ℓ ≤ n^{99/100}`. -/
private theorem perl (B Cw : ℝ) (hB : 0 < B) (hCw : 0 < Cw)
    (hps : ∀ (h M : ℕ) (a r : ℤ) (K₁ K₂ : ℕ) (z : ℝ),
      0 < h → 0 < M → (a = 1 ∨ a = -1) → K₁ ≤ K₂ →
      3 ≤ ((K₂ : ℝ) - K₁) / M → 2 ≤ z → z ≤ ((K₂ : ℝ) - K₁) / M →
      ({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < z → q ∉ (2 * h * M).primeFactors →
            ¬ (q : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℝ) ≤
        B * (((K₂ : ℝ) - K₁) / M) *
          ∏ q ∈ (Finset.range ⌈z⌉₊).filter
              (fun q : ℕ => q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors),
            (1 - 2 / (q : ℝ)))
    (hW : ∀ (z : ℝ) (E : Finset ℕ), 3 ≤ z →
        ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ p ∉ E),
            (1 - 2 / (p : ℝ)) ≤
          Cw * Real.exp (2 * ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p) / Real.log z ^ 2)
    (T : ℕ) (a c : ℤ) (ha : a = 1 ∨ a = -1) (N : ℕ) (hN : 0 < N) (hca : Int.gcd (c - a) N = 1)
    (hN2 : ¬ 2 ∣ N) (hSN : ∑ q ∈ N.primeFactors, (1 : ℝ) / q ≤ 7)
    (n : ℕ) (A w : ℝ) (hn3 : (3 : ℝ) ≤ n) (hK3 : 3 * (N : ℝ) ≤ A) (hA3 : 3 ≤ A)
    (hAz : A ≤ (n : ℝ) ^ ((1 : ℝ) / 100)) (hz₀A : (n : ℝ) ^ ((1 : ℝ) / 100) = A ^ 2) (hAn : A ≤ n)
    (hwz : w * (n : ℝ) ^ ((1 : ℝ) / 100) = n) (hlA : Real.log A = Real.log n / 200)
    (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓw : (ℓ : ℝ) ≤ w) :
    ({p : ℕ | (n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
        (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]) ∧
        ℓ ∣ halfShift a p ∧ halfShift a p ≠ ℓ}.ncard : ℝ) ≤
      B * Cw * Real.exp 16 * (8 * 10 ^ 4) * (1 / ℓ) * (n / (N * Real.log n ^ 2)) := by
  set z₀ : ℝ := (n : ℝ) ^ ((1 : ℝ) / 100) with hz₀
  set S := {p : ℕ | (n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
        (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]) ∧
        ℓ ∣ halfShift a p ∧ halfShift a p ≠ ℓ} with hS
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hz₀n : z₀ ≤ n := by
    rw [hz₀]
    calc (n : ℝ) ^ ((1 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hlogsq : 0 < Real.log n ^ 2 := by positivity
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
  have hℓn : (ℓ : ℝ) ≤ n := by
    have : w ≤ n := by nlinarith
    linarith
  by_cases hne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty]; push_cast; positivity
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨_, he₀, hle₀, hpos₀⟩ := memf a ha n p₀ hn3 hp₀.1.1 hp₀.1.2.1 hp₀.1.2.2.1
  have hℓN : ¬ ℓ ∣ N := not_dvd_N a c N hca p₀ (halfShift a p₀) ℓ he₀ hp₀.1.2.2.2.2.2 hℓp hp₀.2.1
  have hcopℓ : IsCoprime (((2 * ℓ : ℕ) : ℤ)) (N : ℤ) := by
    apply Nat.isCoprime_iff_coprime.2
    apply Nat.Coprime.mul
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hN2
    · exact (Nat.Prime.coprime_iff_not_dvd hℓp).2 hℓN
  set k₀ := halfShift a p₀ / ℓ with hk₀
  -- the length of the range of `k`
  have hdivlo : (n : ℝ) / ℓ ≤ ((n / ℓ : ℕ) : ℝ) + 1 := by
    have h1 := Nat.div_add_mod n ℓ
    have h2 := Nat.mod_lt n hℓp.pos
    have h3 : (n : ℝ) ≤ ℓ * ((n / ℓ : ℕ) + 1) := by
      have : n ≤ ℓ * (n / ℓ + 1) := by nlinarith
      exact_mod_cast this
    rw [div_le_iff₀ hℓ0]; linarith
  have hdivhi : ((n / ℓ : ℕ) : ℝ) ≤ (n : ℝ) / ℓ := Nat.cast_div_le
  have hw0 : 0 < w := by
    by_contra hw0
    push_neg at hw0
    have : w * z₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw0 (by positivity)
    linarith
  have hnw : (n : ℝ) / w = z₀ := by
    rw [← hwz, mul_div_cancel_left₀ z₀ hw0.ne']
  have hnℓ : z₀ ≤ (n : ℝ) / ℓ := by
    rw [← hnw]; exact div_le_div_of_nonneg_left hn0.le (by positivity) hℓw
  have hXe : (((n / ℓ + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (N : ℝ) = (((n / ℓ : ℕ) : ℝ) + 1) / N := by
    push_cast; ring
  have hzN : 3 * A ≤ z₀ / N := by
    rw [le_div_iff₀ hNr, hz₀A]; nlinarith
  have hXlo : z₀ / N ≤ (((n / ℓ : ℕ) : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hNr.le
  have hb2 := hps (2 * ℓ) N a (k₀ : ℤ) 0 (n / ℓ + 1) A (by have := hℓp.pos; omega) hN ha (Nat.zero_le _)
    (by rw [hXe]; linarith) (by linarith) (by rw [hXe]; linarith)
  have hcnt : (S.ncard : ℝ) ≤ B * ((((n / ℓ + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (N : ℝ)) *
      ∏ q ∈ (Finset.range ⌈A⌉₊).filter
        (fun q : ℕ => q.Prime ∧ (q : ℝ) < A ∧ q ∉ (2 * (2 * ℓ) * N).primeFactors),
        (1 - 2 / (q : ℝ)) := by
    refine le_trans (Nat.cast_le.2 ?_) hb2
    refine Set.ncard_le_ncard_of_injOn (fun p => halfShift a p / ℓ) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, he, hle, hpos⟩ := memf a ha n p hn3 hp.1.1 hp.1.2.1 hp.1.2.2.1
      obtain ⟨k, hk⟩ := hp.2.1
      have hkk : halfShift a p / ℓ = k := by rw [hk]; exact Nat.mul_div_cancel_left k hℓp.pos
      obtain ⟨k', hk'⟩ := hp₀.2.1
      have hkk' : k₀ = k' := by rw [hk₀, hk']; exact Nat.mul_div_cancel_left k' hℓp.pos
      simp only [Set.mem_setOf_eq]
      rw [hkk]
      have hpk : ((2 * ℓ : ℕ) : ℤ) * (k : ℤ) + a = p := by
        rw [← he, hk]; push_cast; ring
      have hpk' : ((2 * ℓ : ℕ) : ℤ) * (k' : ℤ) + a = p₀ := by
        rw [← he₀, hk']; push_cast; ring
      refine ⟨Nat.zero_le _, ?_, ?_, ?_⟩
      · have : k ≤ n / ℓ := by
          rw [← hkk]; exact Nat.div_le_div_right hle
        omega
      · rw [hkk']
        have hpp : (p : ℤ) ≡ p₀ [ZMOD N] := hp.1.2.2.2.2.2.trans hp₀.1.2.2.2.2.2.symm
        have h1 := Int.modEq_iff_dvd.1 hpp
        have e : (p₀ : ℤ) - p = ((2 * ℓ : ℕ) : ℤ) * ((k' : ℤ) - k) := by
          rw [← hpk, ← hpk']; ring
        rw [e] at h1
        rw [Int.modEq_iff_dvd]
        exact hcopℓ.symm.dvd_of_dvd_mul_left h1
      · intro q hq hqA _
        rw [hpk]
        have hk1 : k ≠ 1 := by
          rintro rfl; exact hp.2.2 (by rw [hk]; ring)
        have hkm : k ∣ halfShift a p := ⟨ℓ, by rw [hk]; ring⟩
        have hk0 : k ≠ 0 := by rintro rfl; rw [hk] at hpos; simp at hpos
        have hmink : A ≤ (k.minFac : ℝ) := by
          have h1 := Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le
            ((Nat.minFac_dvd k).trans hkm)
          have : z₀ ≤ ((halfShift a p).minFac : ℝ) := hp.1.2.2.2.2.1
          have : z₀ ≤ (k.minFac : ℝ) := le_trans this (by exact_mod_cast h1)
          linarith
        exact not_dvd_mp q k p A hq hqA hmink hp.1.2.2.1
          (le_trans hAn (by exact_mod_cast hp.1.1))
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only at heq
      have d1 := hp₁.2.1
      have d2 := hp₂.2.1
      have hm : halfShift a p₁ = halfShift a p₂ := by
        rw [← Nat.div_mul_cancel d1, ← Nat.div_mul_cancel d2, heq]
      have e1 := (memf a ha n p₁ hn3 hp₁.1.1 hp₁.1.2.1 hp₁.1.2.2.1).2.1
      have e2 := (memf a ha n p₂ hn3 hp₂.1.1 hp₂.1.2.1 hp₂.1.2.2.1).2.1
      rw [hm] at e1
      exact_mod_cast e1.symm.trans e2
    · exact (Set.finite_Iio (n / ℓ + 1)).subset (fun x hx => hx.2.1)
  have hprod := hW A (2 * (2 * ℓ) * N).primeFactors (by linarith)
  have hsum : ∑ q ∈ (2 * (2 * ℓ) * N).primeFactors.filter Nat.Prime, (1 : ℝ) / q ≤ 8 := by
    have h1 := sum_E_le _ _ (fun q hq => mem_E2 ℓ N q hℓp hq)
    have h2 := sum_insert_le' (insert ℓ N.primeFactors) 2 (fun q => (1 : ℝ) / q) (by norm_num)
    have h3 := sum_insert_le' N.primeFactors ℓ (fun q => (1 : ℝ) / q) (by positivity)
    have h4 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have h5 : (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact_mod_cast hℓp.two_le
    linarith
  have hP0 : 0 ≤ ∏ q ∈ (Finset.range ⌈A⌉₊).filter
      (fun q : ℕ => q.Prime ∧ (q : ℝ) < A ∧ q ∉ (2 * (2 * ℓ) * N).primeFactors),
      (1 - 2 / (q : ℝ)) := by
    apply prod_nonneg
    intro q hq
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.1 hq).2.1.two_le
    rw [sub_nonneg, div_le_one (by linarith)]; exact h2
  have hexp : Real.exp (2 * ∑ q ∈ (2 * (2 * ℓ) * N).primeFactors.filter Nat.Prime, (1 : ℝ) / q) ≤
      Real.exp 16 := Real.exp_le_exp.2 (by linarith)
  have hlA2 : Real.log A ^ 2 = Real.log n ^ 2 / (4 * 10 ^ 4) := by rw [hlA]; ring
  rw [hlA2] at hprod
  have hX2 : (((n / ℓ : ℕ) : ℝ) + 1) / N ≤ 2 * (n / ℓ) / N := by
    apply div_le_div_of_nonneg_right _ hNr.le
    have : (1 : ℝ) ≤ n / ℓ := by rw [le_div_iff₀ hℓ0]; linarith
    linarith
  rw [hXe] at hcnt
  calc (S.ncard : ℝ) ≤ B * ((((n / ℓ : ℕ) : ℝ) + 1) / N) * ∏ q ∈ (Finset.range ⌈A⌉₊).filter
        (fun q : ℕ => q.Prime ∧ (q : ℝ) < A ∧ q ∉ (2 * (2 * ℓ) * N).primeFactors),
        (1 - 2 / (q : ℝ)) := hcnt
    _ ≤ B * (2 * (n / ℓ) / N) * (Cw * Real.exp 16 / (Real.log n ^ 2 / (4 * 10 ^ 4))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hX2 hB.le) _ hP0 (by positivity)
        refine le_trans hprod ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp hCw.le
    _ = B * Cw * Real.exp 16 * (8 * 10 ^ 4) * (1 / ℓ) * (n / (N * Real.log n ^ 2)) := by
        field_simp
        ring

end LarsenShiftedCarmichael.P246pBad

open LarsenShiftedCarmichael LarsenShiftedCarmichael.P246pBad

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_bad :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ Y₀ : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ a : ℤ, (a = 1 ∨ a = -1) →
      ∀ (N : ℕ) (c : ℤ) (y : ℝ), 0 < N → Y₀ ≤ y → Int.gcd c N = 1 → Int.gcd (c - a) N = 1 →
      (∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
            (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
            (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) ≤
          C₂ / 2 ^ T * (n / (N * Real.log n ^ 2)) := by
  obtain ⟨B, hB, hps⟩ := LarsenShiftedCarmichael.p246p_pairsieve
  obtain ⟨Cw, hCw, hW, Y₁, hY₁⟩ := LarsenShiftedCarmichael.p246p_wprod
  obtain ⟨Cr, hCr, hrec⟩ := LarsenShiftedCarmichael.p246p_recipap
  refine ⟨B * Cw * Real.exp 16 * (2 * 10 ^ 4 + 48 * 10 ^ 4 * Cr), by positivity, max Y₁ 0, ?_⟩
  intro T hT a ha N c y hN hy hc hca hNq
  have hyY : Y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy0 : 0 ≤ y := le_trans (le_max_right _ _) hy
  have hSN : ∑ q ∈ N.primeFactors, (1 : ℝ) / q ≤ 7 := sumN_le N y hy0 Y₁ hY₁ hyY hNq
  have hN2 : ¬ 2 ∣ N := two_coprime a c ha N hc hca
  have hcop2 : IsCoprime (2 : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hN2)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set K0 : ℝ := max (max (3 * N) ((2 : ℝ) ^ (2 * T + 2))) (3 * 2 ^ T * N) with hK0
  have hev : ∀ᶠ n : ℕ in Filter.atTop, K0 ≤ (n : ℝ) ^ ((1 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K0
  filter_upwards [hev] with n hn
  -- the scales
  set A : ℝ := (n : ℝ) ^ ((1 : ℝ) / 200) with hAdef
  set z₀ : ℝ := (n : ℝ) ^ ((1 : ℝ) / 100) with hz₀
  set w : ℝ := (n : ℝ) ^ ((99 : ℝ) / 100) with hw
  have hK3 : 3 * (N : ℝ) ≤ K0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKT : (2 : ℝ) ^ (2 * T + 2) ≤ K0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKM : 3 * 2 ^ T * (N : ℝ) ≤ K0 := le_max_right _ _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hA3 : 3 ≤ A := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    by_contra hlt
    have h0 : n = 0 := by
      have : (n : ℝ) < 1 := lt_of_not_ge hlt
      exact_mod_cast (by exact_mod_cast this : n < 1) |> Nat.lt_one_iff.1
    rw [hAdef, h0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hA3
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hAn : A ≤ n := by
    rw [hAdef]
    calc (n : ℝ) ^ ((1 : ℝ) / 200) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hz₀A : z₀ = A ^ 2 := by
    rw [hz₀, hAdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hAz : A ≤ z₀ := by rw [hz₀A]; nlinarith
  have hz₀n : z₀ ≤ n := by
    rw [hz₀]
    calc (n : ℝ) ^ ((1 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hwz : w * z₀ = n := by
    rw [hw, hz₀, ← Real.rpow_add hn0]; norm_num
  have hz₀w : z₀ ≤ w := by
    rw [hw, hz₀]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hlogn : 0 < Real.log n := by
    apply Real.log_pos; linarith
  have hlz₀ : Real.log z₀ = Real.log n / 100 := by
    rw [hz₀, Real.log_rpow hn0]; ring
  have hlA : Real.log A = Real.log n / 200 := by
    rw [hAdef, Real.log_rpow hn0]; ring
  have hlw : Real.log w = 99 * Real.log n / 100 := by
    rw [hw, Real.log_rpow hn0]; ring
  have hz₀T : (2 : ℝ) ^ (2 * T + 2) ≤ z₀ := by linarith
  have hn3 : (3 : ℝ) ≤ n := by linarith
  -- the bad set and its two parts
  set Bad := {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
      (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]} with hBad
  have hfinBad : ∀ S : Set ℕ, S ⊆ Bad → S.Finite := by
    intro S hS
    apply (Set.finite_Iio (2 * n)).subset
    intro p hp
    exact (hS hp).2.1
  -- basic facts on an element of `Bad`
  have hmem : ∀ p ∈ Bad, 3 ≤ p ∧ 2 * (halfShift a p : ℤ) + a = p ∧ halfShift a p ≤ n ∧
      0 < halfShift a p := by
    intro p hp
    have hp3 : 3 ≤ p := by
      have : (3 : ℝ) ≤ p := le_trans hn3 (by exact_mod_cast hp.1)
      exact_mod_cast this
    have he := half_eq a ha p hp.2.2.1 hp3
    have hlt : p < 2 * n := hp.2.1
    refine ⟨hp3, he, ?_, ?_⟩
    · have : (p : ℤ) < 2 * n := by exact_mod_cast hlt
      have : (halfShift a p : ℤ) ≤ n := by rcases ha with rfl | rfl <;> omega
      exact_mod_cast this
    · have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      have : (0 : ℤ) < halfShift a p := by rcases ha with rfl | rfl <;> omega
      exact_mod_cast this
  set B1 := {p ∈ Bad | (halfShift a p).Prime} with hB1
  set B2 := {p ∈ Bad | ¬ (halfShift a p).Prime} with hB2
  have hsplit : Bad ⊆ B1 ∪ B2 := by
    intro p hp
    by_cases h : (halfShift a p).Prime
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hBadle : (Bad.ncard : ℝ) ≤ B1.ncard + B2.ncard := by
    have h1 := Set.ncard_le_ncard hsplit (Set.Finite.union (hfinBad B1 (fun p hp => hp.1))
      (hfinBad B2 (fun p hp => hp.1)))
    have h2 := Set.ncard_union_le B1 B2
    have : Bad.ncard ≤ B1.ncard + B2.ncard := le_trans h1 h2
    exact_mod_cast this
  -- the elements of `B1`: `m` is a prime `≡ 1 (mod 2^T)`
  have hm1 : ∀ p ∈ B1, halfShift a p ≡ 1 [MOD 2 ^ T] := by
    intro p hp
    have hnot := hp.1.2.2.2.1
    have hpos := (hmem p hp.1).2.2.2
    unfold InTT at hnot
    push_neg at hnot
    obtain ⟨ℓ, hℓ, hℓ1⟩ := hnot hpos
    rw [Nat.Prime.primeFactors hp.2, mem_singleton] at hℓ
    rw [← hℓ]; exact hℓ1
  have hlogsq : 0 < Real.log n ^ 2 := by positivity
  have hE1sum : ∀ E : Finset ℕ, (∀ q ∈ E, q ∈ insert 2 N.primeFactors) →
      ∑ q ∈ E.filter Nat.Prime, (1 : ℝ) / q ≤ 8 := by
    intro E hE
    have h1 := sum_E_le E _ hE
    have h2 := sum_insert_le' N.primeFactors 2 (fun q => (1 : ℝ) / q) (by norm_num)
    have h3 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    linarith
  -- the bound for `B1`
  have hB1le : (B1.ncard : ℝ) ≤ B * Cw * Real.exp 16 * (2 * 10 ^ 4) / 2 ^ T *
      (n / (N * Real.log n ^ 2)) := by
    by_cases hne : B1.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty]; push_cast; positivity
    obtain ⟨p₀, hp₀⟩ := hne
    set ℓ₀ := halfShift a p₀ with hℓ₀
    have hM : 0 < 2 ^ T * N := by positivity
    have hMr : (0 : ℝ) < 2 ^ T * N := by positivity
    have hwM : 3 * ((2 : ℝ) ^ T * N) ≤ w := by linarith
    have hX1 : 3 * z₀ ≤ (n : ℝ) / (2 ^ T * N) := by
      rw [le_div_iff₀ hMr, ← hwz]; nlinarith
    have hXe : (((n + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / ((2 ^ T * N : ℕ) : ℝ) =
        ((n : ℝ) + 1) / (2 ^ T * N) := by push_cast; ring
    have hXlo : (n : ℝ) / (2 ^ T * N) ≤ ((n : ℝ) + 1) / (2 ^ T * N) :=
      div_le_div_of_nonneg_right (by linarith) hMr.le
    have hb1 := hps 2 (2 ^ T * N) a (ℓ₀ : ℤ) 0 (n + 1) z₀ (by norm_num) hM ha (Nat.zero_le _)
      (by rw [hXe]; linarith) (by linarith) (by rw [hXe]; linarith)
    have hcnt : (B1.ncard : ℝ) ≤ B * ((((n + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / ((2 ^ T * N : ℕ) : ℝ)) *
        ∏ q ∈ (Finset.range ⌈z₀⌉₊).filter
          (fun q : ℕ => q.Prime ∧ (q : ℝ) < z₀ ∧ q ∉ (2 * 2 * (2 ^ T * N)).primeFactors),
          (1 - 2 / (q : ℝ)) := by
      refine le_trans (Nat.cast_le.2 ?_) hb1
      refine Set.ncard_le_ncard_of_injOn (fun p => halfShift a p) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp3, he, hle, hpos⟩ := hmem p hp.1
        obtain ⟨hp3', he', _, _⟩ := hmem p₀ hp₀.1
        simp only [Set.mem_setOf_eq]
        refine ⟨Nat.zero_le _, by omega, ?_, ?_⟩
        · -- the residue class modulo `2^T N`
          have h2T : ((2 ^ T : ℕ) : ℤ) ∣ (ℓ₀ : ℤ) - (halfShift a p : ℤ) := by
            have := Int.natCast_modEq_iff.2 ((hm1 p hp).trans (hm1 p₀ hp₀).symm)
            exact (Int.modEq_iff_dvd.1 this)
          have hNd : (N : ℤ) ∣ (ℓ₀ : ℤ) - (halfShift a p : ℤ) := by
            have hpp : (p : ℤ) ≡ p₀ [ZMOD N] := hp.1.2.2.2.2.2.trans hp₀.1.2.2.2.2.2.symm
            have h1 := Int.modEq_iff_dvd.1 hpp
            have e : (p₀ : ℤ) - p = ((ℓ₀ : ℤ) - (halfShift a p : ℤ)) * 2 := by
              rw [← he, ← he']; ring
            rw [e] at h1
            exact hcop2.symm.dvd_of_dvd_mul_right h1
          have hc2 : IsCoprime ((2 ^ T : ℕ) : ℤ) (N : ℤ) := by push_cast; exact hcop2.pow_left
          have := hc2.mul_dvd h2T hNd
          rw [Int.modEq_iff_dvd]
          push_cast at this ⊢
          exact this
        · intro q hq hqz _
          have e : (halfShift a p : ℤ) * (((2 : ℕ) : ℤ) * (halfShift a p : ℤ) + a) =
              (halfShift a p : ℤ) * (p : ℤ) := by push_cast; rw [he]
          rw [e]
          exact not_dvd_mp q (halfShift a p) p z₀ hq hqz hp.1.2.2.2.2.1 hp.1.2.2.1
            (le_trans hz₀n (by exact_mod_cast hp.1.1))
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only at heq
        have e1 := (hmem p₁ hp₁.1).2.1
        have e2 := (hmem p₂ hp₂.1).2.1
        rw [heq] at e1
        exact_mod_cast e1.symm.trans e2
      · exact (Set.finite_Iio (n + 1)).subset (fun x hx => hx.2.1)
    have hprod := hW z₀ (2 * 2 * (2 ^ T * N)).primeFactors (by linarith)
    have hsum := hE1sum (2 * 2 * (2 ^ T * N)).primeFactors (fun q hq => mem_E1 T N q hq)
    have hP0 : 0 ≤ ∏ q ∈ (Finset.range ⌈z₀⌉₊).filter
        (fun q : ℕ => q.Prime ∧ (q : ℝ) < z₀ ∧ q ∉ (2 * 2 * (2 ^ T * N)).primeFactors),
        (1 - 2 / (q : ℝ)) := by
      apply prod_nonneg
      intro q hq
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.1 hq).2.1.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; exact h2
    have hexp : Real.exp (2 * ∑ q ∈ (2 * 2 * (2 ^ T * N)).primeFactors.filter Nat.Prime, (1 : ℝ) / q) ≤
        Real.exp 16 := Real.exp_le_exp.2 (by linarith)
    have hlz : Real.log z₀ ^ 2 = Real.log n ^ 2 / 10 ^ 4 := by rw [hlz₀]; ring
    rw [hlz] at hprod
    have hX2 : ((n : ℝ) + 1) / (2 ^ T * N) ≤ 2 * n / (2 ^ T * N) :=
      div_le_div_of_nonneg_right (by linarith) hMr.le
    rw [hXe] at hcnt
    calc (B1.ncard : ℝ) ≤ B * (((n : ℝ) + 1) / (2 ^ T * N)) * ∏ q ∈ (Finset.range ⌈z₀⌉₊).filter
          (fun q : ℕ => q.Prime ∧ (q : ℝ) < z₀ ∧ q ∉ (2 * 2 * (2 ^ T * N)).primeFactors),
          (1 - 2 / (q : ℝ)) := hcnt
      _ ≤ B * (2 * n / (2 ^ T * N)) * (Cw * Real.exp 16 / (Real.log n ^ 2 / 10 ^ 4)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hX2 hB.le) _ hP0 (by positivity)
          refine le_trans hprod ?_
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hexp hCw.le
      _ = B * Cw * Real.exp 16 * (2 * 10 ^ 4) / 2 ^ T * (n / (N * Real.log n ^ 2)) := by
          field_simp
  -- the bound for `B2`
  have hB2le : (B2.ncard : ℝ) ≤ B * Cw * Real.exp 16 * (48 * 10 ^ 4 * Cr) / 2 ^ T *
      (n / (N * Real.log n ^ 2)) := by
    set L := (Finset.range (⌊w⌋₊ + 1)).filter
      (fun ℓ : ℕ => ℓ.Prime ∧ z₀ ≤ (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD 2 ^ T]) with hL
    set S2 : ℕ → Set ℕ := fun ℓ => {p ∈ Bad | ℓ ∣ halfShift a p ∧ halfShift a p ≠ ℓ} with hS2
    have hz₀0 : 0 < z₀ := by linarith
    -- every element of `B2` has a prime factor `ℓ ∈ L` of `m`, with `m ≠ ℓ`
    have hcover : B2 ⊆ ⋃ ℓ ∈ L, S2 ℓ := by
      intro p hp
      have hnot := hp.1.2.2.2.1
      obtain ⟨_, he, hle, hpos⟩ := hmem p hp.1
      unfold InTT at hnot
      push_neg at hnot
      obtain ⟨ℓ, hℓ, hℓ1⟩ := hnot hpos
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hℓm := Nat.dvd_of_mem_primeFactors hℓ
      have hne : halfShift a p ≠ ℓ := fun h => hp.2 (h ▸ hℓp)
      have hmin : z₀ ≤ ((halfShift a p).minFac : ℝ) := hp.1.2.2.2.2.1
      have hℓz : z₀ ≤ (ℓ : ℝ) := le_trans hmin (by exact_mod_cast Nat.minFac_le_of_dvd hℓp.two_le hℓm)
      -- the cofactor
      obtain ⟨k, hk⟩ := hℓm
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hk1 : k ≠ 1 := by rintro rfl; exact hne (by rw [hk]; ring)
      have hkm : k ∣ halfShift a p := ⟨ℓ, by rw [hk]; ring⟩
      have hkz : z₀ ≤ (k : ℝ) := by
        have h1 := Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le ((Nat.minFac_dvd k).trans hkm)
        have h2 := Nat.minFac_le (Nat.pos_of_ne_zero hk0)
        have : (halfShift a p).minFac ≤ k := le_trans h1 h2
        exact le_trans hmin (by exact_mod_cast this)
      have hℓw : (ℓ : ℝ) ≤ w := by
        have h1 : (ℓ : ℝ) * k ≤ w * z₀ := by
          rw [hwz]
          have : ((ℓ * k : ℕ) : ℝ) ≤ n := by rw [← hk]; exact_mod_cast hle
          push_cast at this; exact this
        by_contra hc
        push_neg at hc
        have : w * z₀ < (ℓ : ℝ) * k := by
          have hw0 : 0 ≤ w := by positivity
          calc w * z₀ < ℓ * z₀ := mul_lt_mul_of_pos_right hc hz₀0
            _ ≤ ℓ * k := mul_le_mul_of_nonneg_left hkz (by positivity)
        linarith
      simp only [Set.mem_iUnion]
      refine ⟨ℓ, ?_, hp.1, ⟨k, hk⟩, hne⟩
      simp only [hL, mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hℓw), hℓp, hℓz, hℓ1⟩
    have h1 : B2.ncard ≤ ∑ ℓ ∈ L, (S2 ℓ).ncard := by
      refine le_trans (Set.ncard_le_ncard hcover ?_) (ncard_biUnion_le L S2)
      exact Set.Finite.biUnion L.finite_toSet (fun ℓ _ => hfinBad _ (fun p hp => hp.1))
    -- one prime `ℓ`
    have h2 : ∀ ℓ ∈ L, ((S2 ℓ).ncard : ℝ) ≤
        B * Cw * Real.exp 16 * (8 * 10 ^ 4) * (1 / ℓ) * (n / (N * Real.log n ^ 2)) := by
      intro ℓ hℓL
      simp only [hL, mem_filter, mem_range] at hℓL
      obtain ⟨hℓw', hℓp, _, _⟩ := hℓL
      have hℓw : (ℓ : ℝ) ≤ w := by
        have : ℓ ≤ ⌊w⌋₊ := by omega
        exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
      exact perl B Cw hB hCw hps hW T a c ha N hN hca hN2 hSN n A w hn3 (le_trans hK3 hn) hA3 hAz hz₀A
        hAn hwz hlA ℓ hℓp hℓw
    -- the sum over `ℓ`
    have h3 : ∑ ℓ ∈ L, (1 : ℝ) / ℓ ≤ Cr / 2 ^ T * 6 := by
      have hr := hrec T hT z₀ w hz₀T hz₀w
      rw [← hL] at hr
      have hratio : Real.log w / Real.log z₀ = 99 := by
        rw [hlw, hlz₀]; field_simp
      rw [hratio] at hr
      have h99 : Real.log 99 < 5 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc (99 : ℝ) < 2.7182818283 ^ 5 := by norm_num
          _ < Real.exp 1 ^ 5 := by gcongr
      have : Cr / 2 ^ T * (Real.log 99 + 1) ≤ Cr / 2 ^ T * 6 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc (B2.ncard : ℝ) ≤ ∑ ℓ ∈ L, ((S2 ℓ).ncard : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ ℓ ∈ L, B * Cw * Real.exp 16 * (8 * 10 ^ 4) * (1 / ℓ) * (n / (N * Real.log n ^ 2)) :=
          sum_le_sum h2
      _ = B * Cw * Real.exp 16 * (8 * 10 ^ 4) * (∑ ℓ ∈ L, (1 : ℝ) / ℓ) * (n / (N * Real.log n ^ 2)) := by
          rw [mul_sum, sum_mul]
      _ ≤ B * Cw * Real.exp 16 * (8 * 10 ^ 4) * (Cr / 2 ^ T * 6) * (n / (N * Real.log n ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = B * Cw * Real.exp 16 * (48 * 10 ^ 4 * Cr) / 2 ^ T * (n / (N * Real.log n ^ 2)) := by ring
  calc (Bad.ncard : ℝ) ≤ B1.ncard + B2.ncard := hBadle
    _ ≤ B * Cw * Real.exp 16 * (2 * 10 ^ 4) / 2 ^ T * (n / (N * Real.log n ^ 2)) +
        B * Cw * Real.exp 16 * (48 * 10 ^ 4 * Cr) / 2 ^ T * (n / (N * Real.log n ^ 2)) :=
        add_le_add hB1le hB2le
    _ = B * Cw * Real.exp 16 * (2 * 10 ^ 4 + 48 * 10 ^ 4 * Cr) / 2 ^ T *
        (n / (N * Real.log n ^ 2)) := by ring
