/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_cong`, Prove2Me theorem 3f70182e-8247-5956-949e-93713ca97fb3
  https://prove2.me/theorems/3f70182e-8247-5956-949e-93713ca97fb3
Submission 495e0fef-98ec-48a5-b7d6-25b81e58fdec by vincentmele,
  submitted 2026-12-29 17:49 UTC, accepted 2026-12-29 17:50 UTC.
Statement by vincentmele, published 2026-12-29 17:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:50 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_cong`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace M32e

private lemma gcd_one (a : ℤ) (K : ℕ) (hK : 0 < K) (h : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ a)
    (ha2 : ¬ (2 : ℤ) ∣ a) : Int.gcd a ((2 * K : ℕ) : ℤ) = 1 := by
  show Nat.gcd a.natAbs (((2 * K : ℕ) : ℤ)).natAbs = 1
  rw [Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro r hr hra hr2
  rcases (Nat.Prime.dvd_mul hr).1 hr2 with h2 | hK'
  · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2
    subst this
    exact ha2 (Int.natCast_dvd.2 hra)
  · exact h r (Nat.mem_primeFactors.2 ⟨hr, hK', by omega⟩) (Int.natCast_dvd.2 hra)

end M32e

open M32e in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_cong (K : ℕ) (hK : 0 < K) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) (p : ℕ) (hp : p.Prime)
    (hpK : 2 * K < p) :
    ∃ b : ℤ, (∀ k : ℕ, (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] →
        ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)]) ∧
      Int.gcd (b * ((2 * p : ℕ) : ℤ) + 1) ((2 * K : ℕ) : ℤ) = 1 ∧
      Int.gcd b ((2 * K : ℕ) : ℤ) = 1 := by
  have hcop : Nat.Coprime p (2 * K) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hcopZ : IsCoprime (p : ℤ) ((2 * K : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  obtain ⟨m, hm⟩ : ∃ m : ℤ, c = 4 * m + 3 := ⟨c / 4, by omega⟩
  have hK' : ((2 * K : ℕ) : ℤ) = 2 * (K : ℤ) := by push_cast; ring
  have hp' : ((2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by push_cast; ring
  rw [hK'] at huv
  -- the key identity: c - 1 = 2 p b + 4 K v (2m+1) with b = (2m+1) u
  have key : c - 1 = 2 * (p : ℤ) * ((2 * m + 1) * u) + 4 * (K : ℤ) * v * (2 * m + 1) := by
    rw [hm]; linear_combination (-2 * (2 * m + 1)) * huv
  have hodd : ¬ (2 : ℤ) ∣ ((2 * m + 1) * u) := by
    intro h
    rcases Int.prime_two.dvd_or_dvd h with h1 | h1
    · omega
    · have : (2 : ℤ) ∣ u * p + v * (2 * K) := by
        apply dvd_add (Dvd.dvd.mul_right h1 _) ⟨v * K, by ring⟩
      rw [huv] at this; omega
  refine ⟨(2 * m + 1) * u, ?_, ?_, ?_⟩
  · intro k hk
    rw [Int.modEq_iff_dvd] at hk ⊢
    obtain ⟨j, hj⟩ := hk
    rw [hK'] at hj
    push_cast
    refine ⟨p * j + v * (2 * m + 1), ?_⟩
    linear_combination key + (2 * (p : ℤ)) * hj
  · apply gcd_one _ K hK
    · intro ℓ hℓ hdiv
      have hℓK : (ℓ : ℤ) ∣ (K : ℤ) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hℓ)
      have : (ℓ : ℤ) ∣ c := by
        have e : c = ((2 * m + 1) * u * ((2 * p : ℕ) : ℤ) + 1) + 4 * (K : ℤ) * v * (2 * m + 1) := by
          rw [hp']; linear_combination key
        rw [e]
        exact dvd_add hdiv (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓK _) _) _)
      exact (hcK ℓ hℓ).1 this
    · intro h
      have e : ((2 * m + 1) * u * ((2 * p : ℕ) : ℤ) + 1) = 2 * ((2 * m + 1) * u * p) + 1 := by
        rw [hp']; ring
      rw [e] at h
      omega
  · apply gcd_one _ K hK
    · intro ℓ hℓ hdiv
      have hℓK : (ℓ : ℤ) ∣ (K : ℤ) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hℓ)
      have : (ℓ : ℤ) ∣ c - 1 := by
        rw [key]
        exact dvd_add (Dvd.dvd.mul_left hdiv _)
          (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓK _) _) _)
      exact (hcK ℓ hℓ).2 this
    · exact hodd
