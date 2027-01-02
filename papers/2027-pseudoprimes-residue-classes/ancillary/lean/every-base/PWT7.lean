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

/-!
# Stage 5d (7): the auxiliary prime of type T7

The paper, Step 1 of Theorem 9.1: `p₀ ≡ 7 (mod 12)`, `p₀ ≢ 1 (mod 9)`, `p₀ ≢ 1` modulo every prime `≥ 5` of the modulus, `χ_a(p₀) = 1`, `a` a cube
modulo `p₀` (Lemma 7.9 with `ℓ = 3`, here `power_residue_primes`, generator form).  Output: `L = (p₀ - 1)/6`, odd, prime to 3 and to the modulus, with
`a^L ≡ 1 (mod p₀)` (from `a^{(p₀-1)/3} ≡ 1` and `a^{(p₀-1)/2} ≡ 1`), so that `ℓ_a(p₀) ∣ L` is odd.
-/

namespace PW5

open PomeranceWagstaffBases

/-- `a^m ≡ 1` and `a^n ≡ 1` modulo a prime give `a^gcd ≡ 1`. -/
lemma pow_gcd_modEq {a m n p : ℕ} (hp : p.Prime) (hm : a ^ m ≡ 1 [MOD p]) (hn : a ^ n ≡ 1 [MOD p]) :
    a ^ (Nat.gcd m n) ≡ 1 [MOD p] := by
  have hm' : (a : ZMod p) ^ m = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm; simpa using this
  have hn' : (a : ZMod p) ^ n = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn; simpa using this
  have := pow_gcd_eq_one.mpr ⟨hm', hn'⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using this)

theorem exists_T7 {a B : ℕ} (ha : 2 ≤ a) (hs3 : sqfPart a ≠ 3) (hB : 0 < B) (haB : a ∣ B) :
    ∃ p L : ℕ, p.Prime ∧ B + a + 12 < p ∧ p % 12 = 7 ∧ ¬ p ∣ a ∧ jacobiSym (a : ℤ) p = 1 ∧
      0 < L ∧ L < p ∧ Odd L ∧ ¬ 3 ∣ L ∧ Nat.Coprime L B ∧ a ^ L ≡ 1 [MOD p] := by
  obtain ⟨c, hc4, hc9, hcopB, hne, hJc⟩ := exists_c7 ha hs3 hB haB
  have hcW : Nat.Coprime c (36 * B) := by
    have h2 : Nat.Coprime c 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have h3 : Nat.Coprime c 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    have h36 : Nat.Coprime c 36 := by
      have : Nat.Coprime c (2 ^ 2 * 3 ^ 2) :=
        Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 h2) (Nat.Coprime.pow_right 2 h3)
      simpa using this
    exact Nat.Coprime.mul_right h36 hcopB
  have hc31 : c ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
  obtain ⟨p, hp, hNp, ⟨j, hpj⟩, hF, hx⟩ :=
    aux_prime (a := a) (ℓ := 3) (W := 36 * B) (c := c) ha Nat.prime_three (by norm_num) (by positivity)
      (Dvd.dvd.mul_right (by norm_num) _) hcW hc31 (B + a + 12)
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hF4 : ¬ p ≡ 1 [MOD 4] := by
    intro h
    have := (hF 4 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  have hF3 : p ≡ 1 [MOD 3] := (hF 3 (Dvd.dvd.mul_right (by norm_num) _)).mpr hc31
  have hF9 : ¬ p ≡ 1 [MOD 9] := by
    intro h
    have := (hF 9 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  unfold Nat.ModEq at hF4 hF3 hF9
  have hp12 : p % 12 = 7 := by omega
  obtain ⟨L, hL⟩ : ∃ L, p - 1 = 6 * L := ⟨(p - 1) / 6, by omega⟩
  have hLodd : Odd L := by rw [Nat.odd_iff]; omega
  have hLpos : 0 < L := by omega
  have hLlt : L < p := by omega
  have hL3 : ¬ 3 ∣ L := by
    rintro ⟨t, ht⟩
    omega
  have hpa : ¬ p ∣ a := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  -- the Jacobi symbol
  have hJp : jacobiSym (a : ℤ) p = 1 := by
    have h4a : 4 * a ∣ 36 * B := by
      obtain ⟨t, ht⟩ := haB
      exact ⟨9 * t, by rw [ht]; ring⟩
    have hcj : Odd (c ^ j) := Odd.pow (by rw [Nat.odd_iff]; omega)
    have h1 : jacobiSym (a : ℤ) p = jacobiSym (a : ℤ) (c ^ j) :=
      PW2a.jac_congr (by rw [Nat.odd_iff]; exact hpodd) hcj (hpj.of_dvd h4a)
    rw [h1, jacobiSym.pow_right, hJc, one_pow]
  refine ⟨p, L, hp, hNp, hp12, hpa, hJp, hLpos, hLlt, hLodd, hL3, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro q hq hqL hqB
    by_cases hq2 : q = 2
    · subst hq2; exact (Nat.not_even_iff_odd.mpr hLodd) (even_iff_two_dvd.mpr hqL)
    by_cases hq3 : q = 3
    · subst hq3; exact hL3 hqL
    have hq5 : 5 ≤ q := by
      have := hq.two_le
      have h4 : q ≠ 4 := by rintro rfl; norm_num at hq
      omega
    have hcq : ¬ c ≡ 1 [MOD q] := by
      intro h; apply hne q hq hq5 hqB
      unfold Nat.ModEq at h
      rw [h]; exact Nat.mod_eq_of_lt (by omega)
    have hnp : ¬ p ≡ 1 [MOD q] := (hF q (hqB.mul_left 36)).not.mpr hcq
    apply hnp
    have hqp : q ∣ p - 1 := by rw [hL]; exact hqL.mul_left 6
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ p from hp.one_lt.le)).mpr hqp).symm
  · have h3p : 3 ∣ p - 1 := ⟨2 * L, by omega⟩
    have h1 := pow_of_lth_power hp hpa h3p hx
    have e : (p - 1) / 3 = 2 * L := by omega
    rw [e] at h1
    have h2 := PW2a.pow_half_of_jac_one hp hJp
    have e2 : p / 2 = 3 * L := by omega
    rw [e2] at h2
    have := pow_gcd_modEq hp h1 h2
    have eg : Nat.gcd (2 * L) (3 * L) = L := by
      rw [Nat.gcd_mul_right]; simp
    rwa [eg] at this

end PW5
