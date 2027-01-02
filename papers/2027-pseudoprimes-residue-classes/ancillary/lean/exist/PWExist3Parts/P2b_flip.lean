import Mathlib
import P1_chi
import P2a_adm

namespace PW2a

/-! ### The flipping element of Lemma 7.7: a prime `p ∣ sqf(a)`, `p = 2` or `p ≥ 7`, gives a unit `c ≡ 1 (mod 4)` with `χ_a(c) = -1`
that is `≡ 1` modulo every odd prime of `q` except `p` (the paper, Lemma 7.7, the free prime `p*`) -/

/-- The conclusion of the two lemmas below: `c` is prime to `q`, `c ≡ 1 (mod 4)`, `J(a | c) = -1`, and for every odd prime `ℓ ∣ q`,
`x c ≢ 1` and `c ≢ y (mod ℓ)` (so that `x c` and `y c⁻¹` stay admissible). -/
def FlipOK (a q : ℕ) (x y : ℤ) (c : ℕ) : Prop :=
  Nat.Coprime c q ∧ c % 4 = 1 ∧ jacobiSym (a : ℤ) c = -1 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (x * (c : ℤ) ≡ 1 [ZMOD ℓ]) ∧ ¬ ((c : ℤ) ≡ y [ZMOD ℓ])

lemma nat_modEq_one_int {c ℓ : ℕ} (h : c ≡ 1 [MOD ℓ]) : (c : ℤ) ≡ 1 [ZMOD ℓ] := by
  have := Int.natCast_modEq_iff.mpr h
  simpa using this

lemma prime_dvd_cofactor {p e q' ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (h : ℓ ∣ p ^ e * q') : ℓ ∣ q' := by
  rcases (Nat.Prime.dvd_mul hℓ).mp h with h1 | h1
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h1)) hℓp
  · exact h1

lemma exists_flip_two {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hodd : Odd (a.factorization 2))
    {x y : ℤ} (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (x ≡ 1 [ZMOD ℓ]))
    (hy : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (y ≡ 1 [ZMOD ℓ])) : ∃ c, FlipOK a q x y c := by
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  have hj1 : 1 ≤ a.factorization 2 := by obtain ⟨t, ht⟩ := hodd; omega
  obtain ⟨j, hj⟩ : ∃ j, j = a.factorization 2 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = a / 2 ^ a.factorization 2 := ⟨_, rfl⟩
  have hadec : 2 ^ j * a' = a := by rw [hj, ha']; exact Nat.ordProj_mul_ordCompl_eq_self a 2
  have ha'odd : Odd a' := by
    have := Nat.coprime_ordCompl Nat.prime_two ha.ne'
    rw [← ha'] at this
    exact Nat.coprime_two_left.mp this
  obtain ⟨e, he⟩ : ∃ e, e = q.factorization 2 := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = q / 2 ^ q.factorization 2 := ⟨_, rfl⟩
  have hqdec : 2 ^ e * q' = q := by rw [he, hq']; exact Nat.ordProj_mul_ordCompl_eq_self q 2
  have hcopq : Nat.Coprime 2 q' := by
    have := Nat.coprime_ordCompl Nat.prime_two hq0.ne'
    rwa [← hq'] at this
  have hcop : Nat.Coprime (2 ^ e) q' := Nat.Coprime.pow_left e hcopq
  have hj' : hodd = hodd := rfl
  have hjodd : Odd j := by rw [hj]; exact hodd
  have he3 : 3 ≤ e := by
    have h1 : 2 ^ (j + 2) ∣ q := by
      refine Dvd.dvd.trans ?_ hq
      refine ⟨a', ?_⟩
      rw [pow_add, ← hadec]; ring
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0.ne').mp h1
    have hj1' : 1 ≤ j := by rw [hj]; exact hj1
    omega
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop 5 1
  have h8e : 8 ∣ 2 ^ e := by
    have : 2 ^ 3 ∣ 2 ^ e := pow_dvd_pow 2 he3
    simpa using this
  have hc8 : c % 8 = 5 := by
    have := hc1.of_dvd h8e
    unfold Nat.ModEq at this
    omega
  have hcodd : Odd c := by rw [Nat.odd_iff]; omega
  have hc4 : c % 4 = 1 := by omega
  have hcq' : Nat.Coprime c q' := by
    unfold Nat.Coprime; rw [hc2.gcd_eq]; simp
  have hcq : Nat.Coprime c q := by
    rw [← hqdec]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr hcodd)) hcq'
  have ha'q' : a' ∣ q' := by
    have h1 : a' ∣ q := by
      refine Dvd.dvd.trans ?_ hq
      exact ⟨2 ^ j * 4, by rw [← hadec]; ring⟩
    rw [← hqdec] at h1
    have hco : Nat.Coprime a' (2 ^ e) :=
      Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr ha'odd)
    exact hco.dvd_of_dvd_mul_left h1
  have hJ2 : jacobiSym 2 c = -1 := by
    rw [jacobiSym.at_two hcodd, ← ZMod.natCast_mod c 8, hc8]
    decide
  have hJ' : jacobiSym (a' : ℤ) c = 1 := by
    have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a := c) (b := a') hc4 ha'odd
    rw [← h1]
    have h2 : (c : ℤ) % (a' : ℤ) = 1 % (a' : ℤ) := by
      have := nat_modEq_one_int (hc2.of_dvd ha'q')
      exact this
    rw [jacobiSym.mod_left' h2, jacobiSym.one_left]
  refine ⟨c, hcq, hc4, ?_, ?_⟩
  · have : (a : ℤ) = (2 : ℤ) ^ j * (a' : ℤ) := by rw [← hadec]; push_cast; ring
    rw [this, jacobiSym.mul_left, jacobiSym.pow_left, hJ2, hJ', mul_one]
    exact hjodd.neg_one_pow
  · intro ℓ hℓ hℓ2 hℓq
    have hℓq' : ℓ ∣ q' := prime_dvd_cofactor Nat.prime_two hℓ hℓ2 (by rw [hqdec]; exact hℓq)
    have hc1ℓ : (c : ℤ) ≡ 1 [ZMOD ℓ] := nat_modEq_one_int (hc2.of_dvd hℓq')
    refine ⟨fun h => hx ℓ hℓ hℓ2 hℓq ?_, fun h => hy ℓ hℓ hℓ2 hℓq (h.symm.trans hc1ℓ)⟩
    have h1 : x * 1 ≡ x * (c : ℤ) [ZMOD ℓ] := hc1ℓ.symm.mul_left x
    rw [mul_one] at h1
    exact h1.trans h


lemma seven_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  have := hp.two_le
  by_contra hlt
  interval_cases p
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hp
  · exact h5 rfl
  · norm_num at hp

lemma nonsq_mul_sq {p : ℕ} [Fact p.Prime] {n0 s : ZMod p} (hs : s ≠ 0) (h : ¬ IsSquare n0) :
    ¬ IsSquare (s * s * n0) := by
  rintro ⟨t, ht⟩
  apply h
  refine ⟨t / s, ?_⟩
  field_simp
  linear_combination ht

lemma zmod_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff k p).mp h
  have := Nat.le_of_dvd hk this
  omega

/-- A non-square modulo `p ≥ 7` different from two given residues (`n₀, 4 n₀, 9 n₀` are three distinct non-squares). -/
lemma exists_nonsq_avoid {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (u v : ZMod p) :
    ∃ c : ZMod p, ¬ IsSquare c ∧ c ≠ u ∧ c ≠ v := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨n0, hn0⟩ := FiniteField.exists_nonsquare hchar
  have hn00 : n0 ≠ 0 := fun h => hn0 (h ▸ (⟨0, by simp⟩ : IsSquare (0 : ZMod p)))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 3) (by norm_num) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 5) (by norm_num) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 8 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    have hp8 : p ∣ 8 := by assumption
    have hpp : p.Prime := Fact.out
    have : p ∣ 2 ^ 3 := by simpa using hp8
    have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow this)
    omega
  have n1 : ¬ IsSquare ((2 : ZMod p) * 2 * n0) := nonsq_mul_sq h2 hn0
  have n2 : ¬ IsSquare ((3 : ZMod p) * 3 * n0) := nonsq_mul_sq h3 hn0
  have f12 : (2 : ZMod p) * 2 * n0 ≠ n0 := by
    intro h
    have : (3 : ZMod p) * n0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h3 h'
    · exact hn00 h'
  have f13 : (3 : ZMod p) * 3 * n0 ≠ n0 := by
    intro h
    have : (8 : ZMod p) * n0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h8 h'
    · exact hn00 h'
  have f23 : (3 : ZMod p) * 3 * n0 ≠ (2 : ZMod p) * 2 * n0 := by
    intro h
    have : (5 : ZMod p) * n0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h5 h'
    · exact hn00 h'
  by_contra hcon
  push Not at hcon
  have key : ∀ c : ZMod p, ¬ IsSquare c → c = u ∨ c = v := by
    intro c hc
    by_contra h
    push Not at h
    exact h.2 (hcon c hc h.1)
  rcases key n0 hn0 with h1 | h1 <;> rcases key _ n1 with h2' | h2' <;> rcases key _ n2 with h3' | h3' <;>
    first
    | exact f12 (h2'.trans h1.symm)
    | exact f13 (h3'.trans h1.symm)
    | exact f23 (h3'.trans h2'.symm)

lemma exists_flip_odd {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hodd : Odd (a.factorization p)) {x y : ℤ} (hxu : Int.gcd x q = 1)
    (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (x ≡ 1 [ZMOD ℓ]))
    (hy : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (y ≡ 1 [ZMOD ℓ])) : ∃ c, FlipOK a q x y c := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  have hp2 : p ≠ 2 := by omega
  have hj1 : 1 ≤ a.factorization p := by obtain ⟨t, ht⟩ := hodd; omega
  obtain ⟨j, hj⟩ : ∃ j, j = a.factorization p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a / p ^ a.factorization p := ⟨_, rfl⟩
  have hadec : p ^ j * b = a := by rw [hj, hb]; exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hbp : Nat.Coprime p b := by
    have := Nat.coprime_ordCompl hp ha.ne'
    rwa [← hb] at this
  obtain ⟨e, he⟩ : ∃ e, e = q.factorization p := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = q / p ^ q.factorization p := ⟨_, rfl⟩
  have hqdec : p ^ e * q' = q := by rw [he, hq']; exact Nat.ordProj_mul_ordCompl_eq_self q p
  have hcopq : Nat.Coprime p q' := by
    have := Nat.coprime_ordCompl hp hq0.ne'
    rwa [← hq'] at this
  have hcop : Nat.Coprime (p ^ e) q' := Nat.Coprime.pow_left e hcopq
  have hjodd : Odd j := by rw [hj]; exact hodd
  have hj1' : 1 ≤ j := by rw [hj]; exact hj1
  have hpq : p ∣ q := by
    refine Dvd.dvd.trans ?_ (Dvd.dvd.trans (show a ∣ 4 * a from ⟨4, by ring⟩) hq)
    exact ⟨p ^ (j - 1) * b, by rw [← hadec]; cases j with | zero => omega | succ j' => simp [pow_succ]; ring⟩
  have he1 : 1 ≤ e := by
    rw [he]
    exact (hp.dvd_iff_one_le_factorization hq0.ne').mp hpq
  have hpe : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hcop4 : Nat.Coprime 4 (p ^ e) := by
    have h24 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have : Nat.Coprime (2 ^ 2) (p ^ e) := Nat.Coprime.pow 2 e h24
    simpa using this
  have h4q' : 4 ∣ q' := by
    have : 4 ∣ p ^ e * q' := by rw [hqdec]; exact (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
    exact hcop4.dvd_of_dvd_mul_left this
  have hb4 : 4 * b ∣ q' := by
    have h1 : 4 * b ∣ q := by
      refine Dvd.dvd.trans ?_ hq
      exact Nat.mul_dvd_mul_left 4 ⟨p ^ j, by rw [← hadec]; ring⟩
    rw [← hqdec] at h1
    have hco : Nat.Coprime (4 * b) (p ^ e) :=
      Nat.Coprime.mul_left hcop4 (Nat.Coprime.pow_right e hbp.symm)
    exact hco.dvd_of_dvd_mul_left h1
  have hxp : (x : ZMod p) ≠ 0 := by
    intro h
    have h1 : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h
    have h2' : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpq
    have h3 : (p : ℤ) ∣ (Int.gcd x q : ℤ) := Int.dvd_coe_gcd h1 h2'
    rw [hxu] at h3
    have : p ∣ 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  obtain ⟨c0, hc0sq, hc0u, hc0y⟩ := exists_nonsq_avoid hp7 ((x : ZMod p)⁻¹) (y : ZMod p)
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop c0.val 1
  have hcp : (c : ZMod p) = c0 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc1.of_dvd hpe)
    rw [this, ZMod.natCast_zmod_val]
  have hc0 : c0 ≠ 0 := fun h => hc0sq (h ▸ (⟨0, by simp⟩ : IsSquare (0 : ZMod p)))
  have hc4 : c % 4 = 1 := by
    have := hc2.of_dvd h4q'
    unfold Nat.ModEq at this
    omega
  have hcodd : Odd c := by rw [Nat.odd_iff]; omega
  have hcpc : Nat.Coprime c p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    apply hc0
    rw [← hcp]
    exact (ZMod.natCast_eq_zero_iff c p).mpr hd
  have hcq' : Nat.Coprime c q' := by
    unfold Nat.Coprime; rw [hc2.gcd_eq]; simp
  have hcq : Nat.Coprime c q := by
    rw [← hqdec]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right e hcpc) hcq'
  have hJb : jacobiSym (b : ℤ) c = 1 := by
    have hcb : c ≡ 1 [MOD 4 * b] := (hc2.of_dvd hb4)
    have hone : Odd 1 := odd_one
    have := jac_congr (a := b) hcodd hone hcb
    rw [this]; exact jacobiSym.one_right _
  have hJp : jacobiSym (p : ℤ) c = -1 := by
    have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a := c) (b := p) hc4 (hp.odd_of_ne_two hp2)
    rw [← h1]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, hcp]
    exact hc0sq
  refine ⟨c, hcq, hc4, ?_, ?_⟩
  · have : (a : ℤ) = (p : ℤ) ^ j * (b : ℤ) := by rw [← hadec]; push_cast; ring
    rw [this, jacobiSym.mul_left, jacobiSym.pow_left, hJp, hJb, mul_one]
    exact hjodd.neg_one_pow
  · intro ℓ hℓ hℓ2 hℓq
    by_cases hℓp : ℓ = p
    · subst hℓp
      constructor
      · intro h
        have h1 := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr h
        push_cast at h1
        rw [hcp] at h1
        apply hc0u
        exact (eq_inv_of_mul_eq_one_right h1)
      · intro h
        have h1 := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr h
        push_cast at h1
        rw [hcp] at h1
        exact hc0y h1
    · have hℓq' : ℓ ∣ q' := prime_dvd_cofactor hp hℓ hℓp (by rw [hqdec]; exact hℓq)
      have hc1ℓ : (c : ℤ) ≡ 1 [ZMOD ℓ] := nat_modEq_one_int (hc2.of_dvd hℓq')
      refine ⟨fun h => hx ℓ hℓ hℓ2 hℓq ?_, fun h => hy ℓ hℓ hℓ2 hℓq (h.symm.trans hc1ℓ)⟩
      have h1 : x * 1 ≡ x * (c : ℤ) [ZMOD ℓ] := hc1ℓ.symm.mul_left x
      rw [mul_one] at h1
      exact h1.trans h

end PW2a
