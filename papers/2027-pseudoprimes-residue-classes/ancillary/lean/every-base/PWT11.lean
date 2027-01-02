import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWChebMain
import PWRes1
import PWRes3
import PWAux1
import PWAux2
import PWSign
import PWC7
import PWC7b
import PWT7

/-!
# Stage 5d (8): the auxiliary prime of type T11 (for `sqf(a) ∈ {5, 15}`)

The paper, Step 1 of Theorem 9.1: `p₀ ≡ 11 (mod 12)`, `p₀ ≡ 1 (mod 5)`, `p₀ ≢ 1 (mod 25)`, `a` a fifth power modulo `p₀` (Lemma 7.9 with `ℓ = 5`), and
`χ_a(p₀) = 1` automatically.  Output `L = (p₀ - 1)/10`, odd, prime to 3, to 5 and to the modulus, with `a^L ≡ 1 (mod p₀)`.
-/

namespace PW5

open PomeranceWagstaffBases

theorem exists_c11 {a B : ℕ} (ha : 2 ≤ a) (hs : sqfPart a = 5 ∨ sqfPart a = 15) (hB : 0 < B) (haB : a ∣ B) :
    ∃ c : ℕ, c % 12 = 11 ∧ c % 5 = 1 ∧ c % 25 = 6 ∧ Nat.Coprime c B ∧
      (∀ ℓ : ℕ, ℓ.Prime → 7 ≤ ℓ → ℓ ∣ B → c % ℓ ≠ 1) ∧ jacobiSym (a : ℤ) c = 1 := by
  obtain ⟨e2, e3, B1, hBe, hB12, hB13, hB10⟩ := split_six hB
  obtain ⟨e5, B2, hB25, hB1e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB10.ne' 5 (by norm_num)
  have hB2dvd : B2 ∣ B1 := ⟨5 ^ e5, by rw [hB1e]; ring⟩
  have hB20 : 0 < B2 := by
    rcases Nat.eq_zero_or_pos B2 with h | h
    · rw [h] at hB1e; simp at hB1e; omega
    · exact h
  have hB22 : ¬ 2 ∣ B2 := fun h => hB12 (h.trans hB2dvd)
  have hB23 : ¬ 3 ∣ B2 := fun h => hB13 (h.trans hB2dvd)
  have hc300 : Nat.Coprime 300 B2 := by
    have h2 : Nat.Coprime 2 B2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hB22
    have h3 : Nat.Coprime 3 B2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hB23
    have h5 : Nat.Coprime 5 B2 := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hB25
    have : Nat.Coprime (2 ^ 2 * 3 * 5 ^ 2) B2 :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 h2) h3) (Nat.Coprime.pow_left 2 h5)
    simpa using this
  obtain ⟨c, hc1, hc2⟩ := crt_pair hc300 131 (B2 - 1)
  have hc300' : c % 300 = 131 := by unfold Nat.ModEq at hc1; omega
  obtain ⟨hcop2, hne2⟩ := cop_and_ne_one hB20 hc2
  have hBe : B = 2 ^ e2 * (3 ^ e3 * (5 ^ e5 * B2)) := by rw [hBe, hB1e]
  have hcB : Nat.Coprime c B := by
    apply Nat.coprime_of_dvd
    intro q hq hqc hqB
    rw [hBe] at hqB
    rcases (Nat.Prime.dvd_mul hq).mp hqB with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      subst this; omega
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      subst this; omega
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h)
      subst this; omega
    · have := Nat.dvd_gcd hqc h
      rw [hcop2] at this
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨c, by omega, by omega, by omega, hcB, ?_, ?_⟩
  · intro ℓ hℓ hℓ7 hℓB h1
    rw [hBe] at hℓB
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓB with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h); omega
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h); omega
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num : Nat.Prime 5)).mp (hℓ.dvd_of_dvd_pow h); omega
    · apply hne2 ℓ hℓ (by omega) h
      have h2 := hc2.of_dvd h
      have h3 : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
      unfold Nat.ModEq at h2 ⊢
      omega
  · obtain ⟨b, hb0, hab⟩ := sqf_decomp (by omega : 1 ≤ a)
    generalize hsd : sqfPart a = s at hab hs
    have hbB : b ∣ B := (show b ∣ a from ⟨s * b, by rw [hab]; ring⟩).trans haB
    have hbc : Nat.Coprime b c := Nat.Coprime.coprime_dvd_left hbB hcB.symm
    rw [jac_sqf hab hbc]
    have hc4 : c % 4 = 3 := by omega
    have hcodd : Odd c := by rw [Nat.odd_iff]; omega
    have h5' : jacobiSym (5 : ℤ) c = 1 := by
      rw [jac_five_left hcodd]; exact jac_mod5_pos (Or.inl (by omega))
    rcases hs with hs | hs
    · rw [hs]; exact_mod_cast h5'
    · rw [hs]
      have e15 : ((15 : ℕ) : ℤ) = 3 * 5 := by norm_num
      rw [e15, jacobiSym.mul_left, jac_three_eq_one hc4 (by omega), one_mul, h5']

theorem exists_T11 {a B : ℕ} (ha : 2 ≤ a) (hs : sqfPart a = 5 ∨ sqfPart a = 15) (hB : 0 < B) (haB : a ∣ B) :
    ∃ p L : ℕ, p.Prime ∧ B + a + 12 < p ∧ p % 12 = 11 ∧ p % 5 = 1 ∧ ¬ p ∣ a ∧ jacobiSym (a : ℤ) p = 1 ∧
      0 < L ∧ L < p ∧ Odd L ∧ ¬ 3 ∣ L ∧ Nat.Coprime L B ∧ a ^ L ≡ 1 [MOD p] := by
  obtain ⟨c, hc12, hc5, hc25, hcopB, hne, hJc⟩ := exists_c11 ha hs hB haB
  have hcW : Nat.Coprime c (300 * B) := by
    have h2 : Nat.Coprime c 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have h3 : Nat.Coprime c 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    have h5 : Nat.Coprime c 5 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]; omega
    have h300 : Nat.Coprime c 300 := by
      have : Nat.Coprime c (2 ^ 2 * 3 * 5 ^ 2) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 h2) h3) (Nat.Coprime.pow_right 2 h5)
      simpa using this
    exact Nat.Coprime.mul_right h300 hcopB
  have hc51 : c ≡ 1 [MOD 5] := by unfold Nat.ModEq; omega
  obtain ⟨p, hp, hNp, ⟨j, hpj⟩, hF, hx⟩ :=
    aux_prime (a := a) (ℓ := 5) (W := 300 * B) (c := c) ha (by norm_num) (by norm_num) (by positivity)
      (Dvd.dvd.mul_right (by norm_num) _) hcW hc51 (B + a + 12)
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  have hF4 : ¬ p ≡ 1 [MOD 4] := by
    intro h
    have := (hF 4 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  have hF3 : ¬ p ≡ 1 [MOD 3] := by
    intro h
    have := (hF 3 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  have hF5 : p ≡ 1 [MOD 5] := (hF 5 (Dvd.dvd.mul_right (by norm_num) _)).mpr hc51
  have hF25 : ¬ p ≡ 1 [MOD 25] := by
    intro h
    have := (hF 25 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  unfold Nat.ModEq at hF4 hF3 hF5 hF25
  have hp12 : p % 12 = 11 := by omega
  obtain ⟨L, hL⟩ : ∃ L, p - 1 = 10 * L := ⟨(p - 1) / 10, by omega⟩
  have hLodd : Odd L := by rw [Nat.odd_iff]; omega
  have hLpos : 0 < L := by omega
  have hLlt : L < p := by omega
  have hL3 : ¬ 3 ∣ L := by
    rintro ⟨t, ht⟩
    omega
  have hL5 : ¬ 5 ∣ L := by
    rintro ⟨t, ht⟩
    omega
  have hpa : ¬ p ∣ a := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hJp : jacobiSym (a : ℤ) p = 1 := by
    have h4a : 4 * a ∣ 300 * B := by
      obtain ⟨t, ht⟩ := haB
      exact ⟨75 * t, by rw [ht]; ring⟩
    have hcj : Odd (c ^ j) := Odd.pow (by rw [Nat.odd_iff]; omega)
    have h1 : jacobiSym (a : ℤ) p = jacobiSym (a : ℤ) (c ^ j) :=
      PW2a.jac_congr (by rw [Nat.odd_iff]; exact hpodd) hcj (hpj.of_dvd h4a)
    rw [h1, jacobiSym.pow_right, hJc, one_pow]
  refine ⟨p, L, hp, hNp, hp12, hF5, hpa, hJp, hLpos, hLlt, hLodd, hL3, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro q hq hqL hqB
    by_cases hq2 : q = 2
    · subst hq2; exact (Nat.not_even_iff_odd.mpr hLodd) (even_iff_two_dvd.mpr hqL)
    by_cases hq3 : q = 3
    · subst hq3; exact hL3 hqL
    by_cases hq5 : q = 5
    · subst hq5; exact hL5 hqL
    have hq7 : 7 ≤ q := by
      have := hq.two_le
      have h4 : q ≠ 4 := by rintro rfl; norm_num at hq
      have h6 : q ≠ 6 := by rintro rfl; norm_num at hq
      omega
    have hcq : ¬ c ≡ 1 [MOD q] := by
      intro h; apply hne q hq hq7 hqB
      unfold Nat.ModEq at h
      rw [h]; exact Nat.mod_eq_of_lt (by omega)
    have hnp : ¬ p ≡ 1 [MOD q] := (hF q (hqB.mul_left 300)).not.mpr hcq
    apply hnp
    have hqp : q ∣ p - 1 := by rw [hL]; exact hqL.mul_left 10
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ p from hp.one_lt.le)).mpr hqp).symm
  · have h5p : 5 ∣ p - 1 := ⟨2 * L, by omega⟩
    have h1 := pow_of_lth_power hp hpa h5p hx
    have e : (p - 1) / 5 = 2 * L := by omega
    rw [e] at h1
    have h2 := PW2a.pow_half_of_jac_one hp hJp
    have e2 : p / 2 = 5 * L := by omega
    rw [e2] at h2
    have := pow_gcd_modEq hp h1 h2
    have eg : Nat.gcd (2 * L) (5 * L) = L := by
      rw [Nat.gcd_mul_right]; simp
    rwa [eg] at this

end PW5
