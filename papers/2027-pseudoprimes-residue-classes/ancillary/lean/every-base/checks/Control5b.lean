import Mathlib

/-
Stage 5b of the existence chain: semantic control.  The hypothesis `ℓ ≠ 2` of `power_residue_primes` (and of the three other statements of the
Chebotarev route) is needed: with it dropped the statement is FALSE (a = 2, ℓ = 2, W = 8, c = 3: every prime in the set is ≡ 3 mod 8,
and 2 is not a square mod such a prime).  This file PROVES the negation; it proves no mission statement.
-/

namespace Control5b

theorem falsity_power_residue_primes_two :
    ¬ (∀ a ℓ W c : ℕ, 2 ≤ a → ℓ.Prime → 0 < W → ℓ ∣ W → Nat.Coprime c W → c ≡ 1 [MOD ℓ] →
      {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
        ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite) := by
  intro h
  have hinf := h 2 2 8 3 le_rfl Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hord : orderOf ((3 : ℕ) : ZMod 8) = 2 := by
    have : ((3 : ℕ) : ZMod 8) ^ 2 = 1 := by decide
    have hne : ((3 : ℕ) : ZMod 8) ≠ 1 := by decide
    exact orderOf_eq_prime this hne
  apply hinf
  refine Set.Finite.subset (Set.finite_empty) ?_
  intro p hp
  obtain ⟨hpp, ⟨j, hj, hpj⟩, x, hx⟩ := hp
  rw [hord] at hj
  have hjodd : j % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · exfalso
      have h2 : 2 ∣ j := Nat.dvd_of_mod_eq_zero h0
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 hj.symm) h2
    · exact h1
  have h3 : 3 ^ j % 8 = 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hp8 : p % 8 = 3 := by
    have : p % 8 = 3 ^ j % 8 := hpj
    omega
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have : Fact p.Prime := ⟨hpp⟩
  have hsq : IsSquare (2 : ZMod p) := ⟨x, by simpa [sq] using hx.symm⟩
  rcases (ZMod.exists_sq_eq_two_iff hp2).1 hsq with h | h <;> omega

end Control5b
