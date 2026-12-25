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
