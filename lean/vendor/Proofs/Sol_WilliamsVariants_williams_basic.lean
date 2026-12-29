/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.williams_basic`, Prove2Me theorem 2fc4f65b-54c7-5f0f-b589-1d7fe5b57fc5
  https://prove2.me/theorems/2fc4f65b-54c7-5f0f-b589-1d7fe5b57fc5
Submission cb5ab91d-ea14-431c-be1e-7247b070365c by vincentmele,
  submitted 2026-12-24 18:49 UTC, accepted 2026-12-24 18:51 UTC.
Statement by vincentmele, published 2026-12-24 16:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 18:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_williams_basic`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

/-- A squarefree composite number has a prime factor different from any given number. -/
private lemma wb_exists_prime_ne {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) (q : ℕ) :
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

/-- Residues of `n` from the two divisibilities at one odd prime `p`. -/
private lemma wb_mods {p n : ℕ} (hn : 1 ≤ n) (hp2 : p % 2 = 1) (h1 : (p - 1) ∣ (n - 1)) (h2 : (p + 1) ∣ (n + 1)) :
    (p % 4 = 1 → n % 4 = 1) ∧ (p % 4 = 3 → n % 4 = 3) ∧
    (p % 3 = 1 → n % 3 = 1) ∧ (p % 3 = 2 → n % 3 = 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : 4 ∣ n - 1 := dvd_trans (by omega) h1
    omega
  · have : 4 ∣ n + 1 := dvd_trans (by omega) h2
    omega
  · have : 3 ∣ n - 1 := dvd_trans (by omega) h1
    omega
  · have : 3 ∣ n + 1 := dvd_trans (by omega) h2
    omega

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_williams_basic (n : ℕ) :
    (Squarefree n → 1 < n → ¬ n.Prime →
      (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1)) →
      ShuniaWilliams.IsWilliamsNumber n) ∧
    (ShuniaWilliams.IsWilliamsNumber n →
      ¬ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 12 = n % 12) := by
  constructor
  · intro hsq h1 hnp hdiv
    refine ⟨?_, hsq, h1, hnp, hdiv⟩
    by_contra hev
    have h2 : 2 ∣ n := by
      rw [Nat.not_odd_iff_even] at hev
      exact even_iff_two_dvd.mp hev
    obtain ⟨q, hq, hqn, hq2⟩ := wb_exists_prime_ne hsq h1 hnp 2
    have hqodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd h hq2
      · exact h
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have := (hdiv q (by simp [Nat.mem_primeFactors, hq, hqn, show n ≠ 0 by omega])).1
    have h3 : 2 ∣ n - 1 := dvd_trans (by omega) this
    omega
  · rintro ⟨hodd, hsq, h1, hnp, hdiv⟩
    have hnodd : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hn0 : n ≠ 0 := by omega
    have hmem : ∀ p, p.Prime → p ∣ n → p ∈ n.primeFactors := fun p hp hpn => by
      simp [Nat.mem_primeFactors, hp, hpn, hn0]
    have hpodd : ∀ p, p.Prime → p ∣ n → p % 2 = 1 := by
      intro p hp hpn
      rcases hp.eq_two_or_odd with h | h
      · subst h; omega
      · exact h
    have h3n : ¬ 3 ∣ n := by
      intro h3
      obtain ⟨q, hq, hqn, hq3⟩ := wb_exists_prime_ne hsq h1 hnp 3
      have hq2 := hpodd q hq hqn
      have hqq3 : q % 3 = 1 ∨ q % 3 = 2 := by
        have : ¬ 3 ∣ q := by
          intro hd
          exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
        omega
      obtain ⟨hA, hB⟩ := hdiv q (hmem q hq hqn)
      have := wb_mods (by omega) hq2 hA hB
      omega
    refine ⟨h3n, fun p hpm => ?_⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
    have hp2 := hpodd p hp hpn
    have hp3 : p ≠ 3 := fun h => h3n (h ▸ hpn)
    have hp2le := hp.two_le
    obtain ⟨hA, hB⟩ := hdiv p hpm
    have hm := wb_mods (by omega) hp2 hA hB
    have hp3' : p % 3 ≠ 0 := by
      intro h
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
    refine ⟨by omega, ?_⟩
    omega
