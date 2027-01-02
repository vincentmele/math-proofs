import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWRes3
import PWAux2
import PWSign
import PWC7

/-!
# Stage 5d (6): `exists_c7`
-/

namespace PW5

open PomeranceWagstaffBases

lemma jac_pm_one {p c : ℕ} (hcp : ¬ p ∣ c) (hp : p.Prime) :
    jacobiSym (p : ℤ) c = 1 ∨ jacobiSym (p : ℤ) c = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hcp

theorem exists_c7 {a B : ℕ} (ha : 2 ≤ a) (hs3 : sqfPart a ≠ 3) (hB : 0 < B) (haB : a ∣ B) :
    ∃ c : ℕ, c % 4 = 3 ∧ c % 9 = 7 ∧ Nat.Coprime c B ∧ (∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ B → c % ℓ ≠ 1) ∧
      jacobiSym (a : ℤ) c = 1 := by
  obtain ⟨e2, e3, B1, hBe, hB12, hB13, hB10⟩ := split_six hB
  obtain ⟨b, hb0, hab⟩ := sqf_decomp (by omega : 1 ≤ a)
  have hsq : Squarefree (sqfPart a) := PW.sqfPart_squarefree (by omega)
  generalize hsd : sqfPart a = s at hab hs3 hsq
  by_cases hs1 : s = 1
  · -- `a = b²`
    subst hs1
    obtain ⟨c0, hc0, hc0B⟩ := base_class hB12 hB13 hB10
    have hBe' : B = 2 ^ e2 * (3 ^ e3 * (2 ^ 0 * B1)) := by rw [hBe]; simp
    obtain ⟨hcop0, -⟩ := cop_and_ne_one hB10 hc0B
    obtain ⟨h9, hcopB, hne⟩ := c7_props (B := B) (f := 0) (p := 2) (c := c0) (c0 := c0) (N' := 9 * B1)
      Nat.prime_two hBe' hB10 hB12 (Dvd.intro _ rfl) (Dvd.intro_left _ rfl) hc0 hc0B
      (Nat.ModEq.refl _) (by omega) (by omega) (by intro h; omega)
    have hbB : b ∣ B := (show b ∣ a from ⟨b * 1, by rw [hab]; ring⟩).trans haB
    have hbc : Nat.Coprime b c0 := (Nat.Coprime.coprime_dvd_left hbB hcopB.symm)
    refine ⟨c0, by omega, h9, hcopB, hne, ?_⟩
    rw [jac_sqf hab hbc]
    simp
  · -- a prime `p ≠ 3` of `s`
    have hp : ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ≠ 3 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hs1
      have hq3 : q = 3 := hcon q hq hqs
      subst hq3
      obtain ⟨t, ht⟩ := hqs
      by_cases ht1 : t = 1
      · exact hs3 (by rw [ht, ht1])
      · obtain ⟨q', hq', hq't⟩ := Nat.exists_prime_and_dvd ht1
        have hq's : q' ∣ s := by rw [ht]; exact Dvd.dvd.mul_left hq't 3
        have : q' = 3 := hcon q' hq' hq's
        subst this
        obtain ⟨u, hu⟩ := hq't
        have := hsq 3 ⟨u, by rw [ht, hu]; ring⟩
        exact absurd (Nat.isUnit_iff.mp this) (by norm_num)
    obtain ⟨p, hp, hps, hp3⟩ := hp
    have hs0 : s ≠ 0 := hsq.ne_zero
    have hj : Odd (a.factorization p) := by
      have h1 : s.factorization p = 1 := PW2a.fact_one_of_sqf hsq hp hps
      have : a.factorization p = 1 + 2 * b.factorization p := by
        rw [hab, Nat.factorization_mul hs0 (pow_ne_zero 2 hb0.ne'), Finsupp.add_apply, Nat.factorization_pow,
          Finsupp.smul_apply, h1]
        simp
      rw [this]; exact ⟨b.factorization p, by ring⟩
    obtain ⟨j, hjdef⟩ : ∃ j, j = a.factorization p := ⟨_, rfl⟩
    obtain ⟨b', hb'def⟩ : ∃ b', b' = a / p ^ a.factorization p := ⟨_, rfl⟩
    have hdec : p ^ j * b' = a := by rw [hjdef, hb'def]; exact Nat.ordProj_mul_ordCompl_eq_self a p
    have hpb' : Nat.Coprime p b' := by
      have := Nat.coprime_ordCompl hp (by omega : a ≠ 0)
      rwa [← hb'def] at this
    have hjodd : Odd j := by rw [hjdef]; exact hj
    have hb'B : b' ∣ B := (show b' ∣ a from ⟨p ^ j, by rw [← hdec]; ring⟩).trans haB
    have hpnb' : ¬ p ∣ b' := fun h => by
      have := Nat.dvd_gcd (dvd_refl p) h
      rw [hpb'] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    -- the decomposition of `B1` at `p`, the modulus `N'`
    have key : ∃ (f B1' N' : ℕ), B = 2 ^ e2 * (3 ^ e3 * (p ^ f * B1')) ∧ ¬ 2 ∣ B1' ∧ ¬ 3 ∣ B1' ∧ 0 < B1' ∧ ¬ p ∣ B1' ∧
        0 < N' ∧ Nat.Coprime p N' ∧ (p ≠ 2 → 4 ∣ N') ∧ 9 ∣ N' ∧ B1' ∣ N' ∧ b' ∣ N' ∧
        (p ≠ 2 → 4 * b' ∣ N') := by
      by_cases hp2 : p = 2
      · subst hp2
        refine ⟨0, B1, 9 * B1 * b', by rw [hBe]; simp, hB12, hB13, hB10, hB12, ?_, ?_, fun h => absurd rfl h, ?_, ?_, ?_,
          fun h => absurd rfl h⟩
        · exact Nat.mul_pos (Nat.mul_pos (by norm_num) hB10) (by
            rcases Nat.eq_zero_or_pos b' with h | h
            · exfalso; rw [h] at hdec; simp at hdec; omega
            · exact h)
        · refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hB12)) hpb'
        · exact ⟨B1 * b', by ring⟩
        · exact ⟨9 * b', by ring⟩
        · exact ⟨9 * B1, by ring⟩
      · obtain ⟨f, B1', hpB1', hB1e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB10.ne' p hp.ne_one
        have hB1'0 : 0 < B1' := by
          rcases Nat.eq_zero_or_pos B1' with h | h
          · rw [h] at hB1e; simp at hB1e; omega
          · exact h
        have hB1'dvd : B1' ∣ B1 := ⟨p ^ f, by rw [hB1e]; ring⟩
        have hb'0 : 0 < b' := by
          rcases Nat.eq_zero_or_pos b' with h | h
          · exfalso; rw [h] at hdec; simp at hdec; omega
          · exact h
        refine ⟨f, B1', 36 * B1' * b', by rw [hBe, hB1e], fun h => hB12 (h.trans hB1'dvd),
          fun h => hB13 (h.trans hB1'dvd), hB1'0, hpB1', by positivity, ?_, fun _ => ⟨9 * B1' * b', by ring⟩,
          ⟨4 * B1' * b', by ring⟩, ⟨36 * b', by ring⟩, ⟨36 * B1', by ring⟩, fun _ => ⟨9 * B1', by ring⟩⟩
        have hp36 : Nat.Coprime p 36 := by
          have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
          have h3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr hp3
          have : Nat.Coprime p (2 ^ 2 * 3 ^ 2) :=
            Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 h2) (Nat.Coprime.pow_right 2 h3)
          simpa using this
        exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hp36 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpB1')) hpb'
    obtain ⟨f, B1', N', hBe', hB1'2, hB1'3, hB1'0, hpB1', hN0, hpN, hN4, h9N, hB1N, hb'N, h4b'N⟩ := key
    obtain ⟨c0, hc0, hc0B⟩ := base_class hB1'2 hB1'3 hB1'0
    obtain ⟨hcop0, -⟩ := cop_and_ne_one hB1'0 hc0B
    have hcb' : Nat.Coprime c0 b' := cop_base hp hBe' hc0 hcop0 hb'B hpnb'
    have hb'c0 : Nat.Coprime b' c0 := hcb'.symm
    have hηpm : jacobiSym (b' : ℤ) c0 = 1 ∨ jacobiSym (b' : ℤ) c0 = -1 := by
      apply jacobiSym.eq_one_or_neg_one
      rw [Int.gcd_natCast_natCast]; exact hb'c0
    obtain ⟨c1, hc1N, hc14, hc1p, hc1p1, hJp⟩ :=
      exists_sign_class hp hp3 hN0 hpN hN4 (by omega : c0 % 4 = 3) hηpm
    obtain ⟨h9, hcopB, hne⟩ := c7_props hp hBe' hB1'0 hpB1' h9N hB1N hc0 hc0B hc1N hc14 hc1p hc1p1
    refine ⟨c1, hc14, h9, hcopB, hne, ?_⟩
    -- the Jacobi symbol
    have hc1odd : Odd c1 := by rw [Nat.odd_iff]; omega
    have hc0odd : Odd c0 := by rw [Nat.odd_iff]; omega
    have hJb : jacobiSym (b' : ℤ) c1 = jacobiSym (b' : ℤ) c0 := by
      apply PW2a.jac_congr hc1odd hc0odd
      by_cases hp2 : p = 2
      · subst hp2
        have h4 : c1 ≡ c0 [MOD 4] := by unfold Nat.ModEq; omega
        have hb'1 : c1 ≡ c0 [MOD b'] := hc1N.of_dvd hb'N
        have hc4b' : Nat.Coprime 4 b' := by
          have : Nat.Coprime (2 ^ 2) b' := Nat.Coprime.pow_left 2 hpb'
          simpa using this
        exact (Nat.modEq_and_modEq_iff_modEq_mul hc4b').mp ⟨h4, hb'1⟩
      · exact hc1N.of_dvd (h4b'N hp2)
    have hpc1 := jac_pm_one hc1p hp
    have hada : (a : ℤ) = (p : ℤ) ^ j * (b' : ℤ) := by rw [← hdec]; push_cast; ring
    rw [hada, jacobiSym.mul_left, jacobiSym.pow_left, hJb]
    rcases hpc1 with h | h <;> rw [h] at hJp <;> rw [h] <;> rw [← hJp] <;>
      rcases hηpm with h' | h' <;> simp [h', hjodd.neg_one_pow]

end PW5
