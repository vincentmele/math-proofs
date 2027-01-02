import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWRes3
import PWAux2
import PWSign

/-!
# Stage 5d (5): the class `c` of the auxiliary prime of type T7

The paper, proof of Theorem 9.1, Step 1, type T7: a class `c ≡ 7 (mod 12)`, `c ≢ 1 (mod 9)`, `c ≢ 0, 1` modulo every prime `≥ 5` of the modulus, with
`χ_a(c) = 1`; it exists unless `sqf(a) = 3`.  Here `c ≡ 3 (mod 4)`, `c ≡ 7 (mod 9)`, and `c ≡ -1` modulo the part of the modulus prime to 6, except at
a prime `p*` of `sqf(a)` (`p* ≠ 3`), where the component is chosen to make `J(a | c) = 1` (`exists_sign_class`); for `sqf(a) = 1` no choice is needed.
-/

namespace PW5

open PomeranceWagstaffBases

lemma split_six {B : ℕ} (hB : 0 < B) :
    ∃ e2 e3 B1 : ℕ, B = 2 ^ e2 * (3 ^ e3 * B1) ∧ ¬ 2 ∣ B1 ∧ ¬ 3 ∣ B1 ∧ 0 < B1 := by
  obtain ⟨e2, W', hW2, hWe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB.ne' 2 (by norm_num)
  have hW'0 : W' ≠ 0 := by rintro rfl; simp at hWe; omega
  obtain ⟨e3, W1, hW3, hW'e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hW'0 3 (by norm_num)
  have hW1dvd : W1 ∣ W' := ⟨3 ^ e3, by rw [hW'e]; ring⟩
  have hW10 : 0 < W1 := by
    rcases Nat.eq_zero_or_pos W1 with h | h
    · rw [h] at hW'e; simp at hW'e; exact absurd hW'e hW'0
    · exact h
  exact ⟨e2, e3, W1, by rw [hWe, hW'e], fun h => hW2 (h.trans hW1dvd), hW3, hW10⟩

/-- `c ≡ B1' - 1 (mod B1')`: `c` is prime to `B1'`, and `c ≢ 1` modulo every prime `q ≥ 3` of `B1'`. -/
lemma cop_and_ne_one {c0 B1 : ℕ} (hB1 : 0 < B1) (hc : c0 ≡ B1 - 1 [MOD B1]) :
    Nat.Coprime c0 B1 ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ B1 → ¬ c0 ≡ 1 [MOD q] := by
  refine ⟨?_, ?_⟩
  · unfold Nat.Coprime; rw [hc.gcd_eq]
    obtain ⟨d, hd⟩ : ∃ d, B1 = d + 1 := ⟨B1 - 1, by omega⟩
    rw [hd]; simp
  · intro q hq hq2 hqB h
    have h1 : c0 ≡ B1 - 1 [MOD q] := hc.of_dvd hqB
    have h2 : B1 - 1 ≡ 1 [MOD q] := h1.symm.trans h
    have h3 : (B1 - 1) + 1 ≡ 1 + 1 [MOD q] := h2.add_right 1
    have h5 : B1 - 1 + 1 = B1 := by omega
    rw [h5] at h3
    have h6 : 2 ≡ 0 [MOD q] := h3.symm.trans ((Nat.modEq_zero_iff_dvd).mpr hqB)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((Nat.modEq_zero_iff_dvd).mp h6))

lemma c7_props {B e2 e3 f B1' p c c0 N' : ℕ} (hp : p.Prime)
    (hBe : B = 2 ^ e2 * (3 ^ e3 * (p ^ f * B1'))) (hB1'0 : 0 < B1')
    (hpB1' : ¬ p ∣ B1') (h9N : 9 ∣ N') (hB1N : B1' ∣ N')
    (hc0 : c0 % 36 = 7) (hc0B : c0 ≡ B1' - 1 [MOD B1'])
    (hc : c ≡ c0 [MOD N']) (hc4 : c % 4 = 3) (hcp : ¬ p ∣ c) (hcp1 : 5 ≤ p → c % p ≠ 1) :
    c % 9 = 7 ∧ Nat.Coprime c B ∧ ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ B → c % ℓ ≠ 1 := by
  have hc9 : c % 9 = 7 := by
    have := hc.of_dvd h9N
    unfold Nat.ModEq at this; omega
  obtain ⟨hcop0, hne0⟩ := cop_and_ne_one hB1'0 hc0B
  have hcB1 : c ≡ c0 [MOD B1'] := hc.of_dvd hB1N
  have hcopc : Nat.Coprime c B1' := by
    unfold Nat.Coprime; rw [hcB1.gcd_eq]; exact hcop0
  refine ⟨hc9, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro q hq hqc hqB
    rw [hBe] at hqB
    rcases (Nat.Prime.dvd_mul hq).mp hqB with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      subst this; omega
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      subst this; omega
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      subst this; exact hcp hqc
    · have := Nat.dvd_gcd hqc h
      rw [hcopc] at this
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  · intro ℓ hℓ hℓ5 hℓB
    rw [hBe] at hℓB
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓB with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h); omega
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h); omega
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h)
      subst this; exact hcp1 hℓ5
    · intro h1
      apply hne0 ℓ hℓ (by omega) h
      have h2 := hcB1.of_dvd h
      have h3 : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
      unfold Nat.ModEq at h2 ⊢
      omega

lemma base_class {B1 : ℕ} (h2 : ¬ 2 ∣ B1) (h3 : ¬ 3 ∣ B1) (h0 : 0 < B1) :
    ∃ c0 : ℕ, c0 % 36 = 7 ∧ c0 ≡ B1 - 1 [MOD B1] := by
  have hc2 : Nat.Coprime 2 B1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
  have hc3 : Nat.Coprime 3 B1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  have hc36 : Nat.Coprime 36 B1 := by
    have : Nat.Coprime (2 ^ 2 * 3 ^ 2) B1 :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hc2) (Nat.Coprime.pow_left 2 hc3)
    simpa using this
  obtain ⟨c0, h1, h2'⟩ := crt_pair hc36 7 (B1 - 1)
  refine ⟨c0, ?_, h2'⟩
  unfold Nat.ModEq at h1; omega

/-- The base class is prime to every divisor `x` of `B` not divisible by `p`. -/
lemma cop_base {B e2 e3 f B1' p c0 x : ℕ} (hp : p.Prime)
    (hBe : B = 2 ^ e2 * (3 ^ e3 * (p ^ f * B1'))) (hc0 : c0 % 36 = 7) (hcop : Nat.Coprime c0 B1')
    (hx : x ∣ B) (hpx : ¬ p ∣ x) : Nat.Coprime c0 x := by
  apply Nat.coprime_of_dvd
  intro q hq hqc hqx
  have hqB : q ∣ B := hqx.trans hx
  rw [hBe] at hqB
  rcases (Nat.Prime.dvd_mul hq).mp hqB with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    subst this; omega
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    subst this; omega
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    subst this; exact hpx hqx
  · have := Nat.dvd_gcd hqc h
    rw [hcop] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)

end PW5
