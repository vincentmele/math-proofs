/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_cls_plus`, Prove2Me theorem 8120be28-0b0a-51dc-9c7e-d4289dfe7a14
  https://prove2.me/theorems/8120be28-0b0a-51dc-9c7e-d4289dfe7a14
Submission aba32429-c552-45a9-9769-1194f54ccd9a by vincentmele,
  submitted 2026-12-31 02:39 UTC, accepted 2026-12-31 02:40 UTC.
Statement by vincentmele, published 2026-12-31 02:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_cls_plus`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P262AB1C

/-- Multiplying by a sign does not change the gcd. -/
private lemma gcd_eps (ε x : ℤ) (n : ℕ) (hε : ε = 1 ∨ ε = -1) : Int.gcd (ε * x) n = Int.gcd x n := by
  rcases hε with rfl | rfl <;> simp

/-- The Jacobi symbol of a sign at an odd `n` depends only on `n mod 4`. -/
private lemma jac_eps (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n n' : ℕ) (hn : Odd n) (hn' : Odd n')
    (h4 : n % 4 = n' % 4) : jacobiSym ε n = jacobiSym ε n' := by
  rcases hε with rfl | rfl
  · rw [jacobiSym.one_left, jacobiSym.one_left]
  · rw [jacobiSym.at_neg_one hn, jacobiSym.at_neg_one hn', ZMod.χ₄_nat_mod_four n,
      ZMod.χ₄_nat_mod_four n', h4]


private lemma flip (p v' n n' : ℕ) (hp0 : p ≠ 0) (hv'0 : v' ≠ 0) (hv : Odd (p * v')) (hn : Odd n)
    (hn' : Odd n') (h4 : n % 4 = n' % 4) (hmod : (n : ℤ) ≡ (n' : ℤ) [ZMOD v'])
    (h1 : jacobiSym (n' : ℤ) p = 1) :
    jacobiSym ((p * v' : ℕ) : ℤ) n = jacobiSym (n : ℤ) p * jacobiSym ((p * v' : ℕ) : ℤ) n' := by
  rw [jacobiSym.quadratic_reciprocity hv hn, jacobiSym.quadratic_reciprocity hv hn']
  have hsign : ((-1 : ℤ)) ^ (p * v' / 2 * (n / 2)) = (-1) ^ (p * v' / 2 * (n' / 2)) := by
    rw [neg_one_pow_eq_pow_mod_two (R := ℤ) (n := p * v' / 2 * (n / 2)),
      neg_one_pow_eq_pow_mod_two (R := ℤ) (n := p * v' / 2 * (n' / 2))]
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod (p * v' / 2)]
    congr 2
    omega
  have hJ : ∀ m : ℕ, jacobiSym (m : ℤ) (p * v') = jacobiSym (m : ℤ) p * jacobiSym (m : ℤ) v' :=
    fun m => jacobiSym.mul_right' _ hp0 hv'0
  have hJ' : jacobiSym (n : ℤ) v' = jacobiSym (n' : ℤ) v' := jacobiSym.mod_left' hmod
  rw [hsign, hJ n, hJ n', hJ', h1]
  ring




private lemma exists_x (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ x : ℕ, ¬ p ∣ x ∧ ¬ p ∣ 2 * x + 1 ∧ jacobiSym (x : ℤ) p = ε := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rcases hε with rfl | rfl
  · refine ⟨1, ?_, ?_, by simp⟩
    · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  · have key : ∀ b' : ZMod p, ¬ IsSquare b' → 2 * b' + 1 ≠ 0 →
        ∃ x : ℕ, ¬ p ∣ x ∧ ¬ p ∣ 2 * x + 1 ∧ jacobiSym (x : ℤ) p = -1 := by
      intro b' hb' h2b
      refine ⟨b'.val, ?_, ?_, ?_⟩
      · intro h
        apply hb'
        have : (b'.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
        rw [ZMod.natCast_zmod_val] at this
        rw [this]; exact ⟨0, by simp⟩
      · intro h
        apply h2b
        have := (ZMod.natCast_eq_zero_iff _ _).2 h
        push_cast at this
        rwa [ZMod.natCast_zmod_val] at this
      · rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
        simpa using hb'
    obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
      rw [ZMod.ringChar_zmod_n]; omega)
    by_cases h2b : 2 * b + 1 = 0
    · have hb4 : ¬ IsSquare (4 * b) := by
        intro hsq
        apply hb
        have := hsq.mul (⟨(2 : ZMod p)⁻¹, rfl⟩ : IsSquare ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹))
        have e : (4 * b) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) = b := by
          calc (4 * b) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹)
              = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) * b := by ring
            _ = b := by rw [mul_inv_cancel₀ h2]; ring
        rwa [e] at this
      refine key (4 * b) hb4 ?_
      intro h
      apply h3
      have : (2 : ZMod p) * b = -1 := by linear_combination h2b
      linear_combination (-1 : ZMod p) * h + 4 * h2b
    · exact key b hb h2b




private lemma cop_c (Q : ℕ) (hQ : 0 < Q) (B : Finset ℕ) (a : ℤ) (c : ℕ) (r : ℕ → ℕ)
    (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q) (hrv : ∀ ℓ ∈ B, ¬ r ℓ ≡ 0 [MOD ℓ])
    (hacop : Int.gcd a Q = 1) (hc : (c : ℤ) ≡ a [ZMOD Q]) (hcB : ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ]) :
    Nat.Coprime c (Q * ∏ ℓ ∈ B, ℓ) := by
  have hcQ : Nat.Coprime c Q := by
    have h1 : Int.gcd (c : ℤ) (Q : ℤ) = 1 := by
      rw [← Int.gcd_emod, hc, Int.gcd_emod]; exact hacop
    simpa [Int.gcd_natCast_natCast] using h1
  have hcB' : Nat.Coprime c (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (hB ℓ hℓ).1]
    intro hd
    apply hrv ℓ hℓ
    have h0 : c ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).2 hd
    exact (hcB ℓ hℓ).symm.trans h0
  exact Nat.Coprime.mul_right hcQ hcB'

private lemma mod4_c (Q : ℕ) (h4 : 4 ∣ Q) (a : ℤ) (ha4 : a ≡ 3 [ZMOD 4]) (c : ℕ) (hc : (c : ℤ) ≡ a [ZMOD Q]) :
    c % 4 = 3 := by
  have h := (Int.ModEq.of_dvd (by exact_mod_cast h4) hc).trans ha4
  unfold Int.ModEq at h
  omega

private lemma half_cop (q : ℕ) (Q : ℕ) (hQ : Q = Nat.lcm q 8) (hq : 0 < q) (B : Finset ℕ) (a : ℤ) (c : ℕ) (r : ℕ → ℕ)
    (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q) (hrv : ∀ ℓ ∈ B, ¬ r ℓ ≡ 1 [MOD ℓ])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1)
    (hc : (c : ℤ) ≡ a [ZMOD Q]) (hcB : ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ]) (hc4 : c % 4 = 3) :
    Nat.Coprime ((c - 1) / 2) ((Q * ∏ ℓ ∈ B, ℓ) / 2) := by
  have h8Q : 8 ∣ Q := by rw [hQ]; exact Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := by rw [hQ]; exact Nat.dvd_lcm_left _ _
  apply Nat.coprime_of_dvd
  intro k hk hkn hkW
  have hkW' : k ∣ Q * ∏ ℓ ∈ B, ℓ := hkW.trans (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_left (dvd_trans (by norm_num) h8Q) _))
  have hc1 : 1 ≤ c := by omega
  have hkc : k ∣ c - 1 := hkn.trans (Nat.div_dvd_of_dvd (by omega))
  have hc1k : 1 ≡ c [MOD k] := (Nat.modEq_iff_dvd' hc1).2 hkc
  rcases (Nat.Prime.dvd_mul hk).1 hkW' with hkQ | hkB
  · have hkQ' : k ∣ q * 8 := hkQ.trans (by rw [hQ]; exact Nat.lcm_dvd_mul q 8)
    rcases (Nat.Prime.dvd_mul hk).1 hkQ' with hkq | hk8
    · by_cases hk2 : k = 2
      · subst hk2; omega
      · apply ha1 k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩) hk2
        have h1 : (c : ℤ) ≡ a [ZMOD k] := Int.ModEq.of_dvd (by exact_mod_cast hkq.trans hqQ) hc
        have h2 : (1 : ℤ) ≡ (c : ℤ) [ZMOD k] := by
          exact_mod_cast (Int.natCast_modEq_iff (a := 1) (b := c) (n := k)).2 hc1k
        exact Int.modEq_iff_dvd.1 (h2.trans h1)
    · have : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1
        (hk.dvd_of_dvd_pow (show k ∣ 2 ^ 3 by simpa using hk8))
      subst this; omega
  · obtain ⟨ℓ, hℓ, hkℓ⟩ := (Prime.dvd_finset_prod_iff hk.prime _).1 hkB
    have hkℓ' : k = ℓ := (Nat.prime_dvd_prime_iff_eq hk (hB ℓ hℓ).1).1 hkℓ
    subst hkℓ'
    apply hrv k hℓ
    exact (hcB k hℓ).symm.trans hc1k.symm




private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hxy
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs x hx) (hs y hy)).2 hxy)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

private lemma rep (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4]) :
    ∃ a' : ℕ, (a' : ℤ) ≡ a [ZMOD (Nat.lcm q 8 : ℕ)] ∧ Int.gcd a (Nat.lcm q 8 : ℕ) = 1 ∧
      Nat.Coprime a' (Nat.lcm q 8) := by
  set Q := Nat.lcm q 8 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have ha_odd : ¬ (2 : ℤ) ∣ a := by
    intro h
    have h1 : (4 : ℤ) ∣ a - 3 := (Int.ModEq.dvd ha4.symm)
    have h2 : (2 : ℤ) ∣ a - 3 := dvd_trans (by norm_num) h1
    have h3 : (2 : ℤ) ∣ 3 := by
      have := dvd_sub h h2
      simpa using this
    omega
  have haQ : Nat.Coprime a.natAbs Q := by
    have hq' : Nat.Coprime a.natAbs q := by
      have h1 : Nat.Coprime a.natAbs (Nat.lcm q 4) := ha
      exact Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) h1
    have h2 : Nat.Coprime a.natAbs 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h; apply ha_odd; exact Int.natCast_dvd.2 h
    have h8 : Nat.Coprime a.natAbs 8 := by
      have : Nat.Coprime a.natAbs (2 ^ 3) := Nat.Coprime.pow_right 3 h2
      simpa using this
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul q 8) (Nat.Coprime.mul_right hq' h8)
  have haQ' : Int.gcd a (Q : ℤ) = 1 := haQ
  set a' : ℕ := (a % (Q : ℤ)).toNat with ha'
  have ha'eq : (a' : ℤ) = a % (Q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQpos.ne'))
  refine ⟨a', by rw [ha'eq]; exact Int.mod_modEq a Q, haQ', ?_⟩
  have h1 : Int.gcd (a' : ℤ) (Q : ℤ) = 1 := by
    rw [ha'eq, Int.gcd_emod]; exact haQ'
  simpa [Int.gcd_natCast_natCast] using h1

private lemma half_mod (c x p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : c % 2 = 1)
    (h : c ≡ 2 * x + 1 [MOD p]) : (c - 1) / 2 ≡ x [MOD p] := by
  have h1 : 2 * ((c - 1) / 2) + 1 = c := by omega
  have h2 : 2 * ((c - 1) / 2) + 1 ≡ 2 * x + 1 [MOD p] := by rw [h1]; exact h
  have h3 : 2 * ((c - 1) / 2) ≡ 2 * x [MOD p] := Nat.ModEq.add_right_cancel' 1 h2
  have hcop : Nat.gcd p 2 = 1 := by
    have := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    exact this
  exact Nat.ModEq.cancel_left_of_coprime hcop h3

private lemma exists_r (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hex : ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) → ∃ x : ℕ, ¬ ℓ ∣ x ∧ ¬ ℓ ∣ 2 * x + 1 ∧ jacobiSym (x : ℤ) ℓ = ε) :
    ∃ r : ℕ, ¬ r ≡ 0 [MOD ℓ] ∧ ¬ r ≡ 1 [MOD ℓ] ∧ jacobiSym (r : ℤ) ℓ = ε := by
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  rcases hε with rfl | rfl
  · refine ⟨4, ?_, ?_, ?_⟩
    · intro h
      have := (Nat.modEq_zero_iff_dvd).1 h
      have := Nat.le_of_dvd (by norm_num) this; omega
    · intro h
      have := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 4)).1 h.symm
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have := jacobiSym.at_four hodd
      exact_mod_cast this
  · obtain ⟨x, hx0, -, hx⟩ := hex (-1) (Or.inr rfl)
    refine ⟨x, fun h => hx0 ((Nat.modEq_zero_iff_dvd).1 h), fun h => ?_, hx⟩
    have h' : (x : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ℓ] := (Int.natCast_modEq_iff).2 h
    have := jacobiSym.mod_left' (b := ℓ) h'
    rw [hx] at this
    simp at this




private lemma crt_system (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (B : Finset ℕ) (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q)
    (r : ℕ → ℕ) : ∃ c : ℕ, c ≡ a [MOD Q] ∧ ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ] := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r id B (fun ℓ hℓ => (hB ℓ hℓ).1.ne_zero)
    (by
      intro x hx y hy hxy
      exact (Nat.coprime_primes (hB x hx).1 (hB y hy).1).2 hxy)
  have hcop : Nat.Coprime Q (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    exact ((Nat.Prime.coprime_iff_not_dvd (hB ℓ hℓ).1).2 (hB ℓ hℓ).2).symm
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop a k
  refine ⟨x, hx1, fun ℓ hℓ => ?_⟩
  have h1 : x ≡ k [MOD ℓ] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hℓ) hx2
  exact h1.trans (hk ℓ hℓ)

/-- A natural number congruent modulo every prime of a squarefree `m` is congruent modulo `m`. -/
private lemma modEq_of_primes (m : ℕ) (hm : Squarefree m) (c c' : ℕ)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → c ≡ c' [MOD ℓ]) : (c : ℤ) ≡ (c' : ℤ) [ZMOD m] := by
  have hd : (m : ℤ) ∣ (c' : ℤ) - c := by
    have h1 : m ∣ ((c' : ℤ) - c).natAbs := by
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      apply Finset.prod_primes_dvd
      · intro ℓ hℓ; exact (Nat.prime_of_mem_primeFactors hℓ).prime
      · intro ℓ hℓ
        have hℓp := Nat.prime_of_mem_primeFactors hℓ
        have hℓm := Nat.dvd_of_mem_primeFactors hℓ
        have := (Int.natCast_modEq_iff (a := c) (b := c') (n := ℓ)).2 (h ℓ hℓp hℓm)
        exact Int.natCast_dvd.1 (by simpa using (Int.modEq_iff_dvd.1 this))
    exact Int.natCast_dvd.2 h1
  exact Int.modEq_iff_dvd.2 hd




private theorem classlemma (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (S : Finset ℕ) (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * ∏ p ∈ S, p : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 3 ∧ Nat.Coprime ((c - 1) / 2) (W / 2) ∧
      jacobiSym (ε * ((g * ∏ p ∈ S, p : ℕ) : ℤ)) ((c - 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym (ε * ((g * ∏ p ∈ S, p : ℕ) : ℤ)) ℓ := by
  obtain ⟨p₁, hp₁⟩ := hSne
  have hS1 := hS p₁ hp₁
  set S' := S.erase p₁ with hS'
  set v' : ℕ := g * ∏ p ∈ S', p with hv'
  set v : ℕ := g * ∏ p ∈ S, p with hvdef
  have hv : v = p₁ * v' := by
    rw [hvdef, hv', ← Finset.mul_prod_erase S (fun p => p) hp₁]; ring
  have hg0 : 0 < g := hgodd.pos
  have hS'p : ∀ p ∈ S', p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g :=
    fun p hp => hS p (Finset.mem_of_mem_erase hp)
  have hprodS' : 0 < ∏ p ∈ S', p := Finset.prod_pos (fun p hp => (hS'p p hp).1.pos)
  have hv'pos : 0 < v' := Nat.mul_pos hg0 hprodS'
  have hodd5 : ∀ p : ℕ, p.Prime → 5 ≤ p → Odd p := fun p hp h5 => hp.odd_of_ne_two (by omega)
  have hprodSodd : Odd (∏ p ∈ S', p) :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => hodd5 p (hS'p p hp).1 (hS'p p hp).2.1)
  have hv'odd : Odd v' := hgodd.mul hprodSodd
  have hp₁odd : Odd p₁ := hodd5 p₁ hS1.1 hS1.2.1
  have hvodd : Odd v := by rw [hv]; exact hp₁odd.mul hv'odd
  have hv'sq : Squarefree v' := by
    rw [hv', Nat.squarefree_mul_iff]
    refine ⟨?_, hgsq, squarefree_prod_primes S' (fun p hp => (hS'p p hp).1)⟩
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hS'p p hp).1.coprime_iff_not_dvd.2 (hS'p p hp).2.2.2).symm
  set Q := Nat.lcm q 8 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have h8Q : 8 ∣ Q := Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := Nat.dvd_lcm_left _ _
  have hQprime : ∀ k : ℕ, k.Prime → k ∣ Q → k = 2 ∨ k ∣ q := by
    intro k hk hkQ
    have hk' : k ∣ q * 8 := hkQ.trans (Nat.lcm_dvd_mul q 8)
    rcases (Nat.Prime.dvd_mul hk).1 hk' with h | h
    · exact Or.inr h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1
        (hk.dvd_of_dvd_pow (show k ∣ 2 ^ 3 by simpa using h))
  obtain ⟨a', ha'mod, haQ, ha'cop⟩ := rep q hq a ha ha4
  set B₀ : Finset ℕ := (v'.primeFactors ∪ L).filter (fun ℓ => ¬ ℓ ∣ Q) with hB₀
  have hv'pf : ∀ ℓ ∈ v'.primeFactors, ℓ.Prime ∧ ℓ ≠ p₁ := by
    intro ℓ hℓ
    have hp := Nat.prime_of_mem_primeFactors hℓ
    refine ⟨hp, ?_⟩
    rintro rfl
    have hd := Nat.dvd_of_mem_primeFactors hℓ
    rcases (Nat.Prime.dvd_mul hp).1 hd with hg | hprod
    · exact hS1.2.2.2 hg
    · obtain ⟨p, hpS', hdp⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hprod
      have := (Nat.prime_dvd_prime_iff_eq hp (hS'p p hpS').1).1 hdp
      subst this
      exact (Finset.notMem_erase _ _) hpS'
  have hB₀p : ∀ ℓ ∈ B₀, ℓ.Prime ∧ ¬ ℓ ∣ Q ∧ ℓ ≠ p₁ := by
    intro ℓ hℓ
    rw [hB₀, Finset.mem_filter, Finset.mem_union] at hℓ
    rcases hℓ with ⟨h | h, hQℓ⟩
    · exact ⟨(hv'pf ℓ h).1, hQℓ, (hv'pf ℓ h).2⟩
    · exact ⟨(hL ℓ h).1, hQℓ, fun e => (hL ℓ h).2.2.2.2 p₁ hp₁ e⟩
  have hp₁Q : ¬ p₁ ∣ Q := by
    intro h
    rcases hQprime p₁ hS1.1 h with h2 | h2
    · have := hS1.2.1; omega
    · exact hS1.2.2.1 h2
  have hp₁B₀ : p₁ ∉ B₀ := fun h => (hB₀p p₁ h).2.2 rfl
  set B : Finset ℕ := insert p₁ B₀ with hB
  have hBp : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q := by
    intro ℓ hℓ
    rcases Finset.mem_insert.1 hℓ with rfl | h
    · exact ⟨hS1.1, hp₁Q⟩
    · exact ⟨(hB₀p ℓ h).1, (hB₀p ℓ h).2.1⟩
  have hvL : ∀ ℓ ∈ L, ¬ ℓ ∣ v := by
    intro ℓ hℓ hd
    obtain ⟨hℓp, hℓ5, hℓq, hℓg, hℓS⟩ := hL ℓ hℓ
    rw [hvdef] at hd
    rcases (Nat.Prime.dvd_mul hℓp).1 hd with h | h
    · exact hℓg h
    · obtain ⟨p, hpS, hdp⟩ := (Prime.dvd_finset_prod_iff hℓp.prime _).1 h
      exact hℓS p hpS ((Nat.prime_dvd_prime_iff_eq hℓp (hS p hpS).1).1 hdp)
  have hJv : ∀ ℓ ∈ L, jacobiSym (ε * (v : ℤ)) ℓ = 1 ∨ jacobiSym (ε * (v : ℤ)) ℓ = -1 := by
    intro ℓ hℓ
    apply jacobiSym.eq_one_or_neg_one
    rw [gcd_eps ε _ _ hε]
    have : Nat.Coprime v ℓ := ((Nat.Prime.coprime_iff_not_dvd (hL ℓ hℓ).1).2 (hvL ℓ hℓ)).symm
    simpa [Int.gcd_natCast_natCast] using this
  have hexr : ∀ ℓ ∈ L, ∃ r : ℕ, ¬ r ≡ 0 [MOD ℓ] ∧ ¬ r ≡ 1 [MOD ℓ] ∧
      jacobiSym (r : ℤ) ℓ = jacobiSym (ε * (v : ℤ)) ℓ := by
    intro ℓ hℓ
    exact exists_r ℓ (hL ℓ hℓ).1 (hL ℓ hℓ).2.1 _ (hJv ℓ hℓ)
      (fun e he => exists_x ℓ (hL ℓ hℓ).1 (hL ℓ hℓ).2.1 e he)
  choose! rL hrL using hexr
  set r₀ : ℕ → ℕ := fun ℓ => if ℓ ∈ L then rL ℓ else 2 with hr₀
  have hr₀v : ∀ ℓ ∈ B₀, ¬ r₀ ℓ ≡ 0 [MOD ℓ] ∧ ¬ r₀ ℓ ≡ 1 [MOD ℓ] := by
    intro ℓ hℓ
    by_cases hℓL : ℓ ∈ L
    · simp only [hr₀, if_pos hℓL]; exact ⟨(hrL ℓ hℓL).1, (hrL ℓ hℓL).2.1⟩
    · simp only [hr₀, if_neg hℓL]
      have hp := (hB₀p ℓ hℓ).1
      have hne2 : ℓ ≠ 2 := by
        rintro rfl; exact (hB₀p 2 hℓ).2.1 (dvd_trans (by norm_num) h8Q)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := (Nat.modEq_zero_iff_dvd).1 h
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1
        exact hne2 this
      · have h1 := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).1 h.symm
        have : ℓ ∣ 1 := by simpa using h1
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  set W : ℕ := Q * ∏ ℓ ∈ B, ℓ with hW
  have hWpos : 0 < W := Nat.mul_pos hQpos (Finset.prod_pos (fun ℓ hℓ => (hBp ℓ hℓ).1.pos))
  have hQW : Q ∣ W := by rw [hW]; exact dvd_mul_right _ _
  have hBW : ∀ ℓ ∈ B, ℓ ∣ W := fun ℓ hℓ => by
    rw [hW]; exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) hℓ).trans (dvd_mul_left _ _)
  have hp₁v' : ¬ p₁ ∣ v' := fun h => (hv'pf p₁ (Nat.mem_primeFactors.2 ⟨hS1.1, h, hv'pos.ne'⟩)).2 rfl
  have hvsq : Squarefree v := by
    rw [hv, Nat.squarefree_mul_iff]
    exact ⟨(Nat.Prime.coprime_iff_not_dvd hS1.1).2 hp₁v', hS1.1.squarefree, hv'sq⟩
  have hvW : v ∣ W := by
    rw [← Nat.prod_primeFactors_of_squarefree hvsq]
    apply Finset.prod_primes_dvd
    · intro ℓ hℓ; exact (Nat.prime_of_mem_primeFactors hℓ).prime
    · intro ℓ hℓ
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hd : ℓ ∣ p₁ * v' := hv ▸ Nat.dvd_of_mem_primeFactors hℓ
      rcases (Nat.Prime.dvd_mul hℓp).1 hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hℓp hS1.1).1 h1
        subst this
        exact hBW _ (Finset.mem_insert_self _ _)
      · by_cases hℓQ : ℓ ∣ Q
        · exact hℓQ.trans hQW
        · apply hBW
          apply Finset.mem_insert_of_mem
          rw [hB₀, Finset.mem_filter, Finset.mem_union]
          exact ⟨Or.inl (Nat.mem_primeFactors.2 ⟨hℓp, h2, hv'pos.ne'⟩), hℓQ⟩
  have h8vW : 8 * v ∣ W := by
    have hcop8 : Nat.Coprime 8 v := by
      have : Nat.Coprime 2 v := (Nat.coprime_two_left).2 hvodd
      simpa using Nat.Coprime.pow_left 3 this
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop8 (h8Q.trans hQW) hvW
  -- the properties of a class c with the prescribed residues
  have hgood : ∀ x₁ : ℕ, ¬ x₁ ≡ 0 [MOD p₁] → ¬ x₁ ≡ 1 [MOD p₁] → ∀ c : ℕ,
      c ≡ a' [MOD Q] → c ≡ x₁ [MOD p₁] → (∀ ℓ ∈ B₀, c ≡ r₀ ℓ [MOD ℓ]) →
      c % 4 = 3 ∧ (c : ℤ) ≡ a [ZMOD Q] ∧ Nat.Coprime c W ∧ Nat.Coprime ((c - 1) / 2) (W / 2) := by
    intro x₁ hx0 hx1 c hc1 hc2 hc3
    have hcaQ : (c : ℤ) ≡ a [ZMOD Q] := ((Int.natCast_modEq_iff).2 hc1).trans ha'mod
    have hc4 : c % 4 = 3 := mod4_c Q (dvd_trans (by norm_num) h8Q) a ha4 c hcaQ
    set r : ℕ → ℕ := fun ℓ => if ℓ = p₁ then x₁ else r₀ ℓ with hr
    have hcB : ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ] := by
      intro ℓ hℓ
      rcases Finset.mem_insert.1 hℓ with rfl | h
      · simpa [hr] using hc2
      · have hne : ℓ ≠ p₁ := (hB₀p ℓ h).2.2
        simpa [hr, hne] using hc3 ℓ h
    have hr0 : ∀ ℓ ∈ B, ¬ r ℓ ≡ 0 [MOD ℓ] := by
      intro ℓ hℓ
      rcases Finset.mem_insert.1 hℓ with rfl | h
      · simpa [hr] using hx0
      · have hne : ℓ ≠ p₁ := (hB₀p ℓ h).2.2
        simpa [hr, hne] using (hr₀v ℓ h).1
    have hr1 : ∀ ℓ ∈ B, ¬ r ℓ ≡ 1 [MOD ℓ] := by
      intro ℓ hℓ
      rcases Finset.mem_insert.1 hℓ with rfl | h
      · simpa [hr] using hx1
      · have hne : ℓ ≠ p₁ := (hB₀p ℓ h).2.2
        simpa [hr, hne] using (hr₀v ℓ h).2
    exact ⟨hc4, hcaQ, cop_c Q hQpos B a c r hBp hr0 haQ hcaQ hcB,
      half_cop q Q hQ hq B a c r hBp hr1 ha1 hcaQ hcB hc4⟩
  have hexc : ∀ x₁ : ℕ, ∃ c : ℕ, c ≡ a' [MOD Q] ∧ c ≡ x₁ [MOD p₁] ∧ ∀ ℓ ∈ B₀, c ≡ r₀ ℓ [MOD ℓ] := by
    intro x₁
    obtain ⟨c, hc1, hc2⟩ := crt_system Q hQpos a' B hBp (fun ℓ => if ℓ = p₁ then x₁ else r₀ ℓ)
    refine ⟨c, hc1, ?_, fun ℓ hℓ => ?_⟩
    · have := hc2 p₁ (Finset.mem_insert_self _ _); simpa using this
    · have := hc2 ℓ (Finset.mem_insert_of_mem hℓ)
      have hne : ℓ ≠ p₁ := (hB₀p ℓ hℓ).2.2
      simpa [hne] using this
  have hp₁2 : p₁ ≠ 2 := by have := hS1.2.1; omega
  have hvW2 : v ∣ W / 2 := by
    have h2 : 2 * (4 * v) ∣ W := by
      have : 2 * (4 * v) = 8 * v := by ring
      rw [this]; exact h8vW
    exact (dvd_mul_left v 4).trans (Nat.dvd_div_of_mul_dvd h2)
  -- the auxiliary class c₀ (residue 3 at p₁)
  have h3a : ¬ (3 : ℕ) ≡ 0 [MOD p₁] := by
    intro h
    have h1 := Nat.le_of_dvd (by norm_num) ((Nat.modEq_zero_iff_dvd).1 h)
    have := hS1.2.1; omega
  have h3b : ¬ (3 : ℕ) ≡ 1 [MOD p₁] := by
    intro h
    have h1 := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 3)).1 h.symm
    have h2 := Nat.le_of_dvd (by norm_num) h1
    have := hS1.2.1; omega
  obtain ⟨c₀, hc₀1, hc₀2, hc₀3⟩ := hexc 3
  obtain ⟨hc₀4, hc₀a, hc₀cop, hc₀half⟩ := hgood 3 h3a h3b c₀ hc₀1 hc₀2 hc₀3
  set n₀ : ℕ := (c₀ - 1) / 2 with hn₀
  have hn₀odd : Odd n₀ := Nat.odd_iff.2 (by omega)
  have hn₀p₁ : n₀ ≡ 1 [MOD p₁] := half_mod c₀ 1 p₁ hS1.1 hp₁2 (by omega) (by simpa using hc₀2)
  have hJn₀ : jacobiSym (n₀ : ℤ) p₁ = 1 := by
    have h' : (n₀ : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD p₁] := (Int.natCast_modEq_iff).2 hn₀p₁
    have := jacobiSym.mod_left' (b := p₁) h'
    rw [this]; simp
  have hcopvn₀ : Nat.Coprime v n₀ :=
    (Nat.Coprime.coprime_dvd_right hvW2 hc₀half).symm
  have hεcases : jacobiSym (ε * (v : ℤ)) n₀ = 1 ∨ jacobiSym (ε * (v : ℤ)) n₀ = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    rw [gcd_eps ε _ _ hε]
    simpa [Int.gcd_natCast_natCast] using hcopvn₀
  obtain ⟨x, hx0, hx1, hxJ⟩ := exists_x p₁ hS1.1 hS1.2.1 _ hεcases
  have hc1a : ¬ (2 * x + 1) ≡ 0 [MOD p₁] := fun h => hx1 ((Nat.modEq_zero_iff_dvd).1 h)
  have hc1b : ¬ (2 * x + 1) ≡ 1 [MOD p₁] := by
    intro h
    have h1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * x + 1)).1 h.symm
    have h2 : p₁ ∣ 2 * x := by simpa using h1
    rcases (Nat.Prime.dvd_mul hS1.1).1 h2 with h3 | h3
    · exact hp₁2 ((Nat.prime_dvd_prime_iff_eq hS1.1 Nat.prime_two).1 h3)
    · exact hx0 h3
  obtain ⟨c, hc1, hc2, hc3⟩ := hexc (2 * x + 1)
  obtain ⟨hc4, hca, hccop, hchalf⟩ := hgood (2 * x + 1) hc1a hc1b c hc1 hc2 hc3
  set n : ℕ := (c - 1) / 2 with hn
  have hnodd : Odd n := Nat.odd_iff.2 (by omega)
  have hnx : n ≡ x [MOD p₁] := half_mod c x p₁ hS1.1 hp₁2 (by omega) hc2
  have hc8 : c % 8 = c₀ % 8 := by
    have h : c ≡ c₀ [MOD Q] := hc1.trans hc₀1.symm
    have h8 : c ≡ c₀ [MOD 8] := Nat.ModEq.of_dvd h8Q h
    exact h8
  have hn4 : n % 4 = n₀ % 4 := by omega
  have hcc₀ : (c : ℤ) ≡ (c₀ : ℤ) [ZMOD v'] := by
    apply modEq_of_primes v' hv'sq c c₀
    intro ℓ hℓ hℓd
    by_cases hℓQ : ℓ ∣ Q
    · have h : c ≡ c₀ [MOD Q] := hc1.trans hc₀1.symm
      exact Nat.ModEq.of_dvd hℓQ h
    · have hℓB₀ : ℓ ∈ B₀ := by
        rw [hB₀, Finset.mem_filter, Finset.mem_union]
        exact ⟨Or.inl (Nat.mem_primeFactors.2 ⟨hℓ, hℓd, hv'pos.ne'⟩), hℓQ⟩
      exact (hc3 ℓ hℓB₀).trans (hc₀3 ℓ hℓB₀).symm
  have hnn₀ : (n : ℤ) ≡ (n₀ : ℤ) [ZMOD v'] := by
    have hcop2 : IsCoprime (v' : ℤ) 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime v' 2 := ((Nat.coprime_two_left).2 hv'odd).symm
      have h := Int.gcd_natCast_natCast v' 2
      simp only [Nat.cast_ofNat] at h
      rw [h]; exact hc
    have h1 : (v' : ℤ) ∣ (c₀ : ℤ) - c := Int.modEq_iff_dvd.1 hcc₀
    have h2 : (c₀ : ℤ) - c = ((n₀ : ℤ) - n) * 2 := by
      have e1 : (2 * n + 1 : ℕ) = c := by omega
      have e2 : (2 * n₀ + 1 : ℕ) = c₀ := by omega
      have e1' : (c : ℤ) = 2 * n + 1 := by exact_mod_cast e1.symm
      have e2' : (c₀ : ℤ) = 2 * n₀ + 1 := by exact_mod_cast e2.symm
      rw [e1', e2']; ring
    rw [h2] at h1
    exact Int.modEq_iff_dvd.2 (hcop2.dvd_of_dvd_mul_right h1)
  have hflip := flip p₁ v' n n₀ hS1.1.ne_zero hv'pos.ne' (hv ▸ hvodd) hnodd hn₀odd hn4 hnn₀ hJn₀
  rw [← hv] at hflip
  have hJnx : jacobiSym (n : ℤ) p₁ = jacobiSym (ε * (v : ℤ)) n₀ := by
    rw [← hxJ]
    exact jacobiSym.mod_left' ((Int.natCast_modEq_iff).2 hnx)
  have hJe : jacobiSym ε n = jacobiSym ε n₀ := jac_eps ε hε n n₀ hnodd hn₀odd hn4
  have hkey : jacobiSym (ε * (v : ℤ)) n = jacobiSym (n : ℤ) p₁ * jacobiSym (ε * (v : ℤ)) n₀ := by
    rw [jacobiSym.mul_left, hflip, hJe, jacobiSym.mul_left ε (v : ℤ) n₀]; ring
  have hJvn : jacobiSym (ε * (v : ℤ)) n = 1 := by
    rw [hkey, hJnx]
    rcases hεcases with h | h <;> rw [h] <;> norm_num
  refine ⟨W, c, hWpos, by exact_mod_cast h8vW, hqQ.trans hQW, hccop, hc4, hchalf, hJvn,
    Int.ModEq.of_dvd (by exact_mod_cast hqQ) hca, fun ℓ hℓ => ?_⟩
  have hℓp := hL ℓ hℓ
  have hℓQ : ¬ ℓ ∣ Q := by
    intro h
    rcases hQprime ℓ hℓp.1 h with h2 | h2
    · have := hℓp.2.1; omega
    · exact hℓp.2.2.1 h2
  have hℓB₀ : ℓ ∈ B₀ := by
    rw [hB₀, Finset.mem_filter, Finset.mem_union]
    exact ⟨Or.inr hℓ, hℓQ⟩
  refine ⟨hBW ℓ (Finset.mem_insert_of_mem hℓB₀), ?_⟩
  have h1 : c ≡ rL ℓ [MOD ℓ] := by
    have := hc3 ℓ hℓB₀
    simpa [hr₀, hℓ] using this
  have h2 := jacobiSym.mod_left' (b := ℓ) ((Int.natCast_modEq_iff).2 h1)
  rw [h2]
  exact (hrL ℓ hℓ).2.2


end P262AB1C

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_cls_plus (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (S : Finset ℕ) (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * ∏ p ∈ S, p : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 3 ∧ Nat.Coprime ((c - 1) / 2) (W / 2) ∧
      jacobiSym (ε * ((g * ∏ p ∈ S, p : ℕ) : ℤ)) ((c - 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym (ε * ((g * ∏ p ∈ S, p : ℕ) : ℤ)) ℓ :=
  P262AB1C.classlemma q g hq hgodd hgsq S hSne hS L hL a ha ha4 ha1 ε hε
