/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.class_inclusions`, Prove2Me theorem f67ea2eb-9387-528d-b3c9-7ef92e067d58
  https://prove2.me/theorems/f67ea2eb-9387-528d-b3c9-7ef92e067d58
Submission b7b6bb7d-be83-44b4-b002-60643d7713b7 by vincentmele,
  submitted 2026-12-24 19:28 UTC, accepted 2026-12-24 19:29 UTC.
Statement by vincentmele, published 2026-12-24 16:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_class_inclusions`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_howe_criterion_order_two

private lemma ci_exists_prime_ne {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) (q : ℕ) :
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

private lemma ci_sqsub (p : ℕ) (hp : 1 ≤ p) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have : (q + 1) ^ 2 = q * (q + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private lemma ci_odd_prime {n : ℕ} (hp : n.Prime) (h2 : n ≠ 2) : n % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · exact h

private lemma ci_fermat (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (h : p - 1 ∣ n - 1) (a : ℤ) :
    (p : ℤ) ∣ a ^ n - a := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  generalize (a : ZMod p) = x
  obtain ⟨k, hk⟩ := h
  have hnk : n = 1 + (p - 1) * k := by omega
  by_cases hx : x = 0
  · rw [hx]; exact zero_pow (by omega)
  · rw [hnk, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]; simp

private lemma ci_korselt {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hd : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1) : ShuniaWilliams.IsCarmichael n := by
  refine ⟨h1, hnp, fun a => ?_⟩
  have hprod : (∏ p ∈ n.primeFactors, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have : ((∏ p ∈ n.primeFactors, p : ℕ) : ℤ) ∣ a ^ n - a := by
    push_cast
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      exact Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    · intro p hp
      exact ci_fermat p (Nat.prime_of_mem_primeFactors hp) n (by omega) (hd p hp) a
  rwa [hprod] at this

private lemma ci_howe {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hc : ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∃ i : ℕ, n % (p ^ r - 1) = p ^ i % (p ^ r - 1)) :
    ShuniaWilliams.IsCarmichaelOfOrder 2 n :=
  (ShuniaWilliams.howe_criterion_order_two n h1 hnp).mpr ⟨hsq, hc⟩

private lemma ci_dvd_sq (p : ℕ) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : p ^ r - 1 ∣ p ^ 2 - 1 := by
  interval_cases r
  · rw [pow_one]; exact Nat.sub_one_dvd_pow_sub_one p 2
  · exact dvd_refl _

private lemma ci_mem {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) : p ∈ n.primeFactors := by
  simp [Nat.mem_primeFactors, hp, hpn, hn]

private lemma ci_qtwo_odd {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hd : ∀ p ∈ n.primeFactors, p ^ 2 - 1 ∣ n ^ 2 - 1) : n % 2 = 1 := by
  by_contra hev
  have h2 : 2 ∣ n := by omega
  obtain ⟨q, hq, hqn, hq2⟩ := ci_exists_prime_ne hsq h1 hnp 2
  have hqo := ci_odd_prime hq hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h := hd q (ci_mem hq hqn (by omega))
  have h3 : 2 ∣ q ^ 2 - 1 := dvd_trans (show 2 ∣ q - 1 by omega) (by exact Nat.sub_one_dvd_pow_sub_one q 2)
  have h4 : 2 ∣ n ^ 2 - 1 := dvd_trans h3 h
  have h5 : 2 ∣ n ^ 2 := dvd_pow h2 (by norm_num)
  have h6 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

private lemma ci_sc_odd {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hd : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1) : n % 2 = 1 := by
  by_contra hev
  have h2 : 2 ∣ n := by omega
  obtain ⟨q, hq, hqn, hq2⟩ := ci_exists_prime_ne hsq h1 hnp 2
  have hqo := ci_odd_prime hq hq2
  have h := hd q (ci_mem hq hqn (by omega))
  have h3 : 2 ∣ n - 1 := dvd_trans (show 2 ∣ q - 1 by omega) h
  omega

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_class_inclusions :
    (∀ w : ℕ, IsRigidOrderTwo w →
      IsSuperCarmichael w ∧ ShuniaWilliams.IsCarmichael w ∧ ShuniaWilliams.IsCarmichaelOfOrder 2 w ∧
        Odd w ∧ IsQTwo w) ∧
    (∀ N : ℕ, IsSuperCarmichael N → ShuniaWilliams.IsCarmichael N ∧ Odd N ∧ N % 12 = 1) ∧
    (∀ n : ℕ, ShuniaWilliams.IsWilliamsNumber n → IsQTwo n) ∧
    (∀ n : ℕ, ShuniaWilliams.IsCarmichaelOfOrder 2 n → IsQTwo n) ∧
    (∀ n : ℕ, IsQTwo n → Odd n ∧ ∀ p ∈ n.primeFactors, Nat.Coprime n (p ^ 2 - 1)) ∧
    (∀ n : ℕ, ShuniaWilliams.IsWilliamsNumber n → ¬ IsSuperCarmichael n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a)
    rintro w ⟨hsq, h1, hnp, hd⟩
    have hd1 : ∀ p ∈ w.primeFactors, p - 1 ∣ w - 1 := fun p hp =>
      dvd_trans (by exact Nat.sub_one_dvd_pow_sub_one p 2) (hd p hp)
    have hqt : IsQTwo w := ⟨hsq, h1, hnp, fun p hp =>
      dvd_trans (hd p hp) (by exact Nat.sub_one_dvd_pow_sub_one w 2)⟩
    refine ⟨⟨hsq, h1, hnp, fun p hp => ⟨hd1 p hp, ?_⟩⟩, ci_korselt hsq h1 hnp hd1, ?_, ?_, hqt⟩
    · have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      refine dvd_trans ?_ (hd p hp)
      rw [ci_sqsub p hp1]
      exact Dvd.intro_left _ rfl
    · refine ci_howe hsq h1 hnp fun p hp r hr1 hr2 => ⟨0, ?_⟩
      have hdr : p ^ r - 1 ∣ w - 1 := dvd_trans (ci_dvd_sq p r hr1 hr2) (hd p hp)
      have : 1 ≡ w [MOD p ^ r - 1] := (Nat.modEq_iff_dvd' (by omega)).mpr hdr
      rw [pow_zero]; exact this.symm
    · exact Nat.odd_iff.mpr (ci_qtwo_odd hsq h1 hnp hqt.2.2.2)
  · -- (b)
    rintro N ⟨hsq, h1, hnp, hd⟩
    have hd1 : ∀ p ∈ N.primeFactors, p - 1 ∣ N - 1 := fun p hp => (hd p hp).1
    have hodd := ci_sc_odd hsq h1 hnp hd1
    refine ⟨ci_korselt hsq h1 hnp hd1, Nat.odd_iff.mpr hodd, ?_⟩
    have hN0 : N ≠ 0 := by omega
    -- mod 4 from any odd prime, mod 3 from a prime different from 3
    obtain ⟨p, hp, hpn, hp2⟩ := ci_exists_prime_ne hsq h1 hnp 2
    obtain ⟨q, hq, hqn, hq3⟩ := ci_exists_prime_ne hsq h1 hnp 3
    have hpo := ci_odd_prime hp hp2
    have hqo : q ≠ 2 := by rintro rfl; omega
    have hqo' := ci_odd_prime hq hqo
    have hq3' : q % 3 ≠ 0 := by
      intro h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
    obtain ⟨hpa, hpb⟩ := hd p (ci_mem hp hpn hN0)
    obtain ⟨hqa, hqb⟩ := hd q (ci_mem hq hqn hN0)
    have h4 : N % 4 = 1 := by
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h | h
      · have : 4 ∣ N - 1 := dvd_trans (by omega) hpa
        omega
      · have : 4 ∣ N - 1 := dvd_trans (by omega) hpb
        omega
    have h3 : N % 3 = 1 := by
      have : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases this with h | h
      · have : 3 ∣ N - 1 := dvd_trans (by omega) hqa
        omega
      · have : 3 ∣ N - 1 := dvd_trans (by omega) hqb
        omega
    omega
  · -- (c)
    rintro n ⟨hodd, hsq, h1, hnp, hd⟩
    refine ⟨hsq, h1, hnp, fun p hp => ?_⟩
    obtain ⟨ha, hb⟩ := hd p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have e1 := ci_sqsub p hp1
    have e2 := ci_sqsub n (by omega)
    rw [e1, e2]
    exact mul_dvd_mul ha hb
  · -- (d)
    intro n hcar
    obtain ⟨h1, hnp, _⟩ := id hcar
    obtain ⟨hsq, hcond⟩ := (ShuniaWilliams.howe_criterion_order_two n h1 hnp).mp hcar
    refine ⟨hsq, h1, hnp, fun p hp => ?_⟩
    obtain ⟨i, hi⟩ := hcond p hp 2 (by norm_num) le_rfl
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hm : n ≡ p ^ i [MOD p ^ 2 - 1] := hi
    have hp2 : p ^ 2 ≡ 1 [MOD p ^ 2 - 1] :=
      ((Nat.modEq_iff_dvd' hp1).mpr (dvd_refl _)).symm
    have h5 : n ^ 2 ≡ 1 [MOD p ^ 2 - 1] := by
      calc n ^ 2 ≡ (p ^ i) ^ 2 [MOD p ^ 2 - 1] := hm.pow 2
        _ = (p ^ 2) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≡ 1 ^ i [MOD p ^ 2 - 1] := hp2.pow i
        _ = 1 := one_pow i
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h5.symm
  · -- (e)
    rintro n ⟨hsq, h1, hnp, hd⟩
    refine ⟨Nat.odd_iff.mpr (ci_qtwo_odd hsq h1 hnp hd), fun p hp => ?_⟩
    have hcop : Nat.Coprime (n ^ 2 - 1) n := by
      have h : Nat.Coprime (n ^ 2 - 1) (n ^ 2) := by
        have h0 : Nat.Coprime (n ^ 2 - 1) (n ^ 2 - 1 + 1) :=
          Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        have e : n ^ 2 - 1 + 1 = n ^ 2 := by
          have := Nat.one_le_pow 2 n (by omega); omega
        rwa [e] at h0
      exact Nat.Coprime.coprime_dvd_right (dvd_pow_self n (by norm_num)) h
    exact (Nat.Coprime.coprime_dvd_left (hd p hp) hcop).symm
  · -- (f)
    rintro n ⟨hodd, hsq, h1, hnp, hd⟩ ⟨_, _, _, hsc⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpm := ci_mem hp hpn (by omega)
    have ha := (hd p hpm).2
    have hb := (hsc p hpm).2
    have : p + 1 ∣ (n + 1) - (n - 1) := Nat.dvd_sub ha hb
    have e : (n + 1) - (n - 1) = 2 := by omega
    rw [e] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
