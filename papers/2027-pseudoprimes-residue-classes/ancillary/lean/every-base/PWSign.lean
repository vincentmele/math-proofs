import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes3
import PWAux2

/-!
# Stage 5d (4): sign control at a prime of `sqf(a)`

The class `c` of the auxiliary prime of type T7 (the paper, Step 1 of Theorem 9.1) must have `J(a | c) = 1`.  A prime `p*` of `sqf(a)` other than 3
lets one choose the component of `c` at `p*` (modulo 8 if `p* = 2`, modulo `p*` if `p* ≥ 5`) with a prescribed Jacobi symbol `J(p* | c)`,
without changing `c` modulo any modulus prime to `p*`.
-/

namespace PW5

lemma exists_res_sign {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    ∃ r : ℕ, r % p ≠ 0 ∧ r % p ≠ 1 ∧ jacobiSym (r : ℤ) p = η := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hη with rfl | rfl
  · refine ⟨4, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
    have hg : Int.gcd (2 : ℤ) p = 1 := by
      have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]; exact h2
    have := jacobiSym.sq_one' hg
    simpa using this
  · have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
    have hx0 : x ≠ 0 := by rintro rfl; exact hx ⟨0, by simp⟩
    have hx1 : x ≠ 1 := by rintro rfl; exact hx ⟨1, by simp⟩
    have hval0 : x.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have hval1 : x.val ≠ 1 := by
      intro h; apply hx1
      rw [← ZMod.natCast_zmod_val x, h]; simp
    refine ⟨x.val, by rw [Nat.mod_eq_of_lt (ZMod.val_lt x)]; exact hval0,
      by rw [Nat.mod_eq_of_lt (ZMod.val_lt x)]; exact hval1, ?_⟩
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx

lemma jac_two_mod8 {c : ℕ} (hc : c % 8 = 7 ∨ c % 8 = 3) :
    jacobiSym 2 c = if c % 8 = 7 then 1 else -1 := by
  have hodd : Odd c := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.at_two hodd, ← ZMod.natCast_mod c 8]
  rcases hc with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Sign control at a prime `p ≠ 3`: given `c0 ≡ 3 (mod 4)`, a modulus `N` prime to `p` (a multiple of 4 if `p` is odd) and a sign `η`, there is
`c₁ ≡ c0 (mod N)`, `c₁ ≡ 3 (mod 4)`, `p ∤ c₁`, `c₁ ≢ 1 (mod p)` (for `p ≥ 5`), with `J(p | c₁) = η`. -/
theorem exists_sign_class {p N c0 : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hN : 0 < N) (hpN : Nat.Coprime p N)
    (hN4 : p ≠ 2 → 4 ∣ N) (hc0 : c0 % 4 = 3) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    ∃ c1 : ℕ, c1 ≡ c0 [MOD N] ∧ c1 % 4 = 3 ∧ ¬ p ∣ c1 ∧ (5 ≤ p → c1 % p ≠ 1) ∧
      jacobiSym (p : ℤ) c1 = η := by
  by_cases hp2 : p = 2
  · subst hp2
    have h8N : Nat.Coprime 8 N := by
      have : Nat.Coprime (2 ^ 3) N := Nat.Coprime.pow_left 3 hpN
      simpa using this
    obtain ⟨c1, hc1a, hc1b⟩ := crt_pair h8N (if η = 1 then 7 else 3) c0
    have hr : (if η = 1 then 7 else 3) % 8 = 7 ∨ (if η = 1 then 7 else 3) % 8 = 3 := by
      split_ifs <;> simp
    have hc18 : c1 % 8 = (if η = 1 then 7 else 3) := by
      have := hc1a; unfold Nat.ModEq at this
      rw [this]; split_ifs <;> simp
    have hc14 : c1 % 4 = 3 := by split_ifs at hc18 <;> omega
    refine ⟨c1, hc1b, hc14, ?_, by omega, ?_⟩
    · intro h; omega
    · have := jac_two_mod8 (c := c1) (by split_ifs at hc18 <;> omega)
      simp only [Nat.cast_ofNat]
      rw [this]
      rcases hη with rfl | rfl
      · simp [hc18]
      · simp [hc18]
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    have h4N := hN4 hp2
    -- the residue mod p
    obtain ⟨r, hr0, hr1, hrJ⟩ := exists_res_sign hp hp5
      (η := η * (if p % 4 = 3 then -1 else 1)) (by
        rcases hη with rfl | rfl <;> split_ifs <;> simp)
    obtain ⟨c1, hc1a, hc1b⟩ := crt_pair hpN r c0
    have hc14 : c1 % 4 = 3 := by
      have := hc1b.of_dvd h4N
      unfold Nat.ModEq at this; omega
    have hc1p : c1 % p = r % p := hc1a
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨c1, hc1b, hc14, ?_, fun _ => by rw [hc1p]; exact hr1, ?_⟩
    · intro h
      apply hr0
      rw [← hc1p]; exact Nat.mod_eq_zero_of_dvd h
    · have hrec := jacobiSym.quadratic_reciprocity_if (a := p) (b := c1) hpodd (by omega)
      rw [← hrec]
      have hJc : jacobiSym (c1 : ℤ) p = jacobiSym (r : ℤ) p := by
        rw [jacobiSym.mod_left (c1 : ℤ) p, jacobiSym.mod_left (r : ℤ) p]
        have : ((c1 : ℤ) % (p : ℤ)) = ((r : ℤ) % (p : ℤ)) := by
          have h := hc1p
          zify at h
          exact_mod_cast h
        rw [this]
      rw [hJc, hrJ]
      by_cases h3 : p % 4 = 3
      · rcases hη with rfl | rfl <;> simp [h3, hc14]
      · rcases hη with rfl | rfl <;> simp [h3]

end PW5
