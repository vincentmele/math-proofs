/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.sign_pattern_constraints`, Prove2Me theorem 0dc0cb9a-e5ff-5ad4-9f54-bcd33eb37532
  https://prove2.me/theorems/0dc0cb9a-e5ff-5ad4-9f54-bcd33eb37532
Submission cce72035-57fa-4531-8543-c7781132a2bd by vincentmele,
  submitted 2026-12-24 19:31 UTC, accepted 2026-12-24 19:31 UTC.
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_sign_pattern_constraints`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_WilliamsVariants_williams_basic

private lemma sp_exists_prime_ne {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) (q : ℕ) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ q := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨m, rfl⟩ := hpn
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    refine ⟨r, hr, Dvd.dvd.mul_left hrm _, ?_⟩
    rintro rfl
    exact hr.not_isUnit (hsq r (Nat.mul_dvd_mul_left r hrm))
  · exact ⟨p, hp, hpn, hpq⟩

private lemma sp_mem {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) : p ∈ n.primeFactors := by
  simp [Nat.mem_primeFactors, hp, hpn, hn]

private lemma sp_odd_prime {n : ℕ} (hp : n.Prime) (h2 : n ≠ 2) : n % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · exact h

/-- divisibilities in `ℤ` against the natural-number ones -/
private lemma sp_d1 {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    ((p : ℤ) - 1 ∣ (n : ℤ) - 1) ↔ (p - 1 ∣ n - 1) := by
  have e1 : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by omega
  have e2 : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by omega
  rw [← e1, ← e2, Int.natCast_dvd_natCast]

private lemma sp_d2 {p n : ℕ} :
    ((p : ℤ) + 1 ∣ (n : ℤ) - -1) ↔ (p + 1 ∣ n + 1) := by
  have e1 : (((p + 1 : ℕ)) : ℤ) = (p : ℤ) + 1 := by push_cast; ring
  have e2 : (((n + 1 : ℕ)) : ℤ) = (n : ℤ) - -1 := by push_cast; ring
  rw [← e1, ← e2, Int.natCast_dvd_natCast]

private lemma sp_d3 {p n : ℕ} (hn : 1 ≤ n) :
    ((p : ℤ) + 1 ∣ (n : ℤ) - 1) ↔ (p + 1 ∣ n - 1) := by
  have e1 : (((p + 1 : ℕ)) : ℤ) = (p : ℤ) + 1 := by push_cast; ring
  have e2 : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by omega
  rw [← e1, ← e2, Int.natCast_dvd_natCast]

private lemma sp_zmod_aux : ∀ x : ZMod 12, x ^ 2 = 1 → x ≠ -x := by decide

private lemma sp_zmod_sq (n : ℕ) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) : ((n : ZMod 12)) ^ 2 = 1 := by
  rw [← ZMod.natCast_mod n 12]
  have : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_sign_pattern_constraints (n : ℕ) :
    (HasSignPattern 1 (-1) n ↔ ShuniaWilliams.IsWilliamsNumber n) ∧
    (HasSignPattern 1 1 n ↔ IsSuperCarmichael n) ∧
    (HasSignPattern (-1) 1 n →
      Odd n ∧ n % 12 = 1 ∧ Even n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p % 12 = 11) ∧
    (HasSignPattern (-1) (-1) n → Odd n ∧ n % 12 = 11) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hsq, h1, hnp, hd⟩
      refine (williams_basic n).1 hsq h1 hnp fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      obtain ⟨ha, hb⟩ := hd p hp
      exact ⟨(sp_d1 hp1 (by omega)).mp ha, sp_d2.mp hb⟩
    · rintro ⟨_, hsq, h1, hnp, hd⟩
      refine ⟨hsq, h1, hnp, fun p hp => ?_⟩
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      obtain ⟨ha, hb⟩ := hd p hp
      exact ⟨(sp_d1 hp1 (by omega)).mpr ha, sp_d2.mpr hb⟩
  · constructor
    · rintro ⟨hsq, h1, hnp, hd⟩
      refine ⟨hsq, h1, hnp, fun p hp => ?_⟩
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      obtain ⟨ha, hb⟩ := hd p hp
      exact ⟨(sp_d1 hp1 (by omega)).mp ha, (sp_d3 (by omega)).mp hb⟩
    · rintro ⟨hsq, h1, hnp, hd⟩
      refine ⟨hsq, h1, hnp, fun p hp => ?_⟩
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      obtain ⟨ha, hb⟩ := hd p hp
      exact ⟨(sp_d1 hp1 (by omega)).mpr ha, (sp_d3 (by omega)).mpr hb⟩
  · -- (−1, 1)
    rintro ⟨hsq, h1, hnp, hd⟩
    have hn0 : n ≠ 0 := by omega
    have hodd : n % 2 = 1 := by
      by_contra hev
      obtain ⟨q, hq, hqn, hq2⟩ := sp_exists_prime_ne hsq h1 hnp 2
      have hqo := sp_odd_prime hq hq2
      obtain ⟨_, hb⟩ := hd q (sp_mem hq hqn hn0)
      have : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have := dvd_trans this hb
      have : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast (show 2 ∣ n by omega)
      omega
    -- the residue of an odd prime factor modulo 4 and 3
    have hmod : ∀ p ∈ n.primeFactors, p % 2 = 1 ∧
        (p % 4 = 1 → n % 4 = 3) ∧ (p % 4 = 3 → n % 4 = 1) ∧
        (p % 3 = 1 → n % 3 = 2) ∧ (p % 3 = 2 → n % 3 = 1) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hpo : p % 2 = 1 := sp_odd_prime hpp (by rintro rfl; omega)
      obtain ⟨ha, hb⟩ := hd p hp
      refine ⟨hpo, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have : (4 : ℤ) ∣ (p : ℤ) - 1 := by omega
        have := dvd_trans this ha
        omega
      · have : (4 : ℤ) ∣ (p : ℤ) + 1 := by omega
        have := dvd_trans this hb
        omega
      · have : (3 : ℤ) ∣ (p : ℤ) - 1 := by omega
        have := dvd_trans this ha
        omega
      · have : (3 : ℤ) ∣ (p : ℤ) + 1 := by omega
        have := dvd_trans this hb
        omega
    have h3n : n % 3 ≠ 0 := by
      intro h3
      obtain ⟨q, hq, hqn, hq3⟩ := sp_exists_prime_ne hsq h1 hnp 3
      have hq3' : q % 3 ≠ 0 := by
        intro h
        exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have := hmod q (sp_mem hq hqn hn0)
      omega
    -- p ≡ -n (mod 12) for every prime factor
    have hpn12 : ∀ p ∈ n.primeFactors, (p : ZMod 12) = -(n : ZMod 12) := by
      intro p hp
      have hm := hmod p hp
      have hp3 : p % 3 ≠ 0 := by
        intro h
        have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
          (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mod_eq_zero h)).symm
        subst this
        have := Nat.dvd_of_mem_primeFactors hp
        omega
      have hdv : (12 : ℤ) ∣ (p : ℤ) + n := by omega
      have : (((p : ℤ) + n : ℤ) : ZMod 12) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hdv
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    have hprod : (n : ZMod 12) = (-(n : ZMod 12)) ^ n.primeFactors.card := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod, Finset.prod_congr rfl hpn12, Finset.prod_const]
    have hx2 := sp_zmod_sq n hodd h3n
    have hne := sp_zmod_aux _ hx2
    rcases Nat.even_or_odd' n.primeFactors.card with ⟨k, hk | hk⟩
    · have hx1 : (n : ZMod 12) = 1 := by
        rw [hprod, hk, pow_mul, neg_sq, hx2, one_pow]
      have hn12 : n % 12 = 1 := by
        have := (ZMod.natCast_eq_natCast_iff' n 1 12).mp (by simpa using hx1)
        omega
      refine ⟨Nat.odd_iff.mpr hodd, hn12, ⟨k, by omega⟩, fun p hp => ?_⟩
      have h := hpn12 p hp
      rw [hx1] at h
      have h' : (p : ZMod 12) = ((11 : ℕ) : ZMod 12) := by rw [h]; decide
      have := (ZMod.natCast_eq_natCast_iff' p 11 12).mp h'
      omega
    · exfalso
      apply hne
      conv_lhs => rw [hprod, hk, pow_succ, pow_mul, neg_sq, hx2, one_pow, one_mul]
  · -- (−1, −1)
    rintro ⟨hsq, h1, hnp, hd⟩
    have hn0 : n ≠ 0 := by omega
    have hodd : n % 2 = 1 := by
      by_contra hev
      obtain ⟨q, hq, hqn, hq2⟩ := sp_exists_prime_ne hsq h1 hnp 2
      have hqo := sp_odd_prime hq hq2
      obtain ⟨ha, _⟩ := hd q (sp_mem hq hqn hn0)
      have : (2 : ℤ) ∣ (q : ℤ) - 1 := by omega
      have := dvd_trans this ha
      have : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast (show 2 ∣ n by omega)
      omega
    obtain ⟨p, hp, hpn, hp2⟩ := sp_exists_prime_ne hsq h1 hnp 2
    obtain ⟨q, hq, hqn, hq3⟩ := sp_exists_prime_ne hsq h1 hnp 3
    have hpo := sp_odd_prime hp hp2
    have hq3' : q % 3 ≠ 0 := by
      intro h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
    obtain ⟨hpa, hpb⟩ := hd p (sp_mem hp hpn hn0)
    obtain ⟨hqa, hqb⟩ := hd q (sp_mem hq hqn hn0)
    have h4 : n % 4 = 3 := by
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h | h
      · have : (4 : ℤ) ∣ (p : ℤ) - 1 := by omega
        have := dvd_trans this hpa
        omega
      · have : (4 : ℤ) ∣ (p : ℤ) + 1 := by omega
        have := dvd_trans this hpb
        omega
    have h3 : n % 3 = 2 := by
      have : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases this with h | h
      · have : (3 : ℤ) ∣ (q : ℤ) - 1 := by omega
        have := dvd_trans this hqa
        omega
      · have : (3 : ℤ) ∣ (q : ℤ) + 1 := by omega
        have := dvd_trans this hqb
        omega
    exact ⟨Nat.odd_iff.mpr hodd, by omega⟩
