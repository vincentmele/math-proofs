/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210c_lift`, Prove2Me theorem cbaf4b44-2841-5078-b677-61be517a8fb0
  https://prove2.me/theorems/cbaf4b44-2841-5078-b677-61be517a8fb0
Submission 3bd8c841-93f2-4d40-bd26-4bdc71bf0286 by vincentmele,
  submitted 2026-12-24 17:06 UTC, accepted 2026-12-24 17:06 UTC.
Statement by vincentmele, published 2026-12-24 17:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210c_lift`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_HigherCarmichael_p210c_lift (ℓ k : ℕ) (hℓ : ℓ.Prime) (h3 : ℓ ≠ 3) (p q : ℤ) (hpq : (ℓ : ℤ) ∣ q - p)
    (hp : (ℓ : ℤ) ^ k ∣ p ^ 3 - 1) (hq : (ℓ : ℤ) ^ k ∣ q ^ 3 - 1) : (ℓ : ℤ) ^ k ∣ q - p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hℓp : ¬ (ℓ : ℤ) ∣ p := by
    intro h
    have h1 : (ℓ : ℤ) ∣ p ^ 3 - 1 := (dvd_pow_self _ hk.ne').trans hp
    have h2 : (ℓ : ℤ) ∣ p ^ 3 := dvd_pow h (by norm_num)
    have h3' : (ℓ : ℤ) ∣ 1 := by
      have := dvd_sub h2 h1
      simpa using this
    exact hpr.not_dvd_one h3'
  have hℓ3 : ¬ (ℓ : ℤ) ∣ 3 := by
    intro h
    have : ℓ ∣ 3 := by exact_mod_cast h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp this)
  have hn : ¬ (ℓ : ℤ) ∣ q ^ 2 + q * p + p ^ 2 := by
    intro h
    have h1 : (ℓ : ℤ) ∣ 3 * p ^ 2 := by
      have e : 3 * p ^ 2 = (q ^ 2 + q * p + p ^ 2) - (q - p) * (q + 2 * p) := by ring
      rw [e]
      exact dvd_sub h (dvd_mul_of_dvd_left hpq _)
    rcases hpr.dvd_or_dvd h1 with h2 | h2
    · exact hℓ3 h2
    · exact hℓp (hpr.dvd_of_dvd_pow h2)
  have hcop : IsCoprime ((ℓ : ℤ) ^ k) (q ^ 2 + q * p + p ^ 2) :=
    (((Irreducible.coprime_iff_not_dvd hpr.irreducible).mpr hn)).pow_left
  have hmul : (ℓ : ℤ) ^ k ∣ (q - p) * (q ^ 2 + q * p + p ^ 2) := by
    have e : (q - p) * (q ^ 2 + q * p + p ^ 2) = (q ^ 3 - 1) - (p ^ 3 - 1) := by ring
    rw [e]
    exact dvd_sub hq hp
  exact hcop.dvd_of_dvd_mul_right hmul
