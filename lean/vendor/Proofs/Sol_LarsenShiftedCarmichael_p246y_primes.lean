/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246y_primes`, Prove2Me theorem 2722f752-63ed-50b3-bc97-245c054b8efb
  https://prove2.me/theorems/2722f752-63ed-50b3-bc97-245c054b8efb
Submission 07f549d3-13d0-4113-a724-b5167652aeb0 by vincentmele,
  submitted 2026-12-29 23:01 UTC, accepted 2026-12-29 23:03 UTC.
Statement by vincentmele, published 2026-12-29 22:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246y_primes`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P257Y2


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

private lemma dir_system (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (hQa : Nat.Coprime a Q) (B : Finset ℕ)
    (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q) (r : ℕ → ℕ) (hr : ∀ ℓ ∈ B, Nat.Coprime (r ℓ) ℓ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ a [MOD Q] ∧ ∀ ℓ ∈ B, p ≡ r ℓ [MOD ℓ] := by
  obtain ⟨c, hc1, hc2⟩ := crt_system Q hQ a B hB r
  have hcQ : Nat.Coprime c Q := by
    have := Nat.ModEq.gcd_eq hc1
    unfold Nat.Coprime at hQa ⊢
    rw [this]; exact hQa
  have hcB : Nat.Coprime c (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    have := Nat.ModEq.gcd_eq (hc2 ℓ hℓ)
    unfold Nat.Coprime at hr ⊢
    rw [this]; exact hr ℓ hℓ
  have hcop : Nat.Coprime c (Q * ∏ ℓ ∈ B, ℓ) := Nat.Coprime.mul_right hcQ hcB
  haveI : NeZero (Q * ∏ ℓ ∈ B, ℓ) :=
    ⟨(Nat.mul_pos hQ (Finset.prod_pos (fun ℓ hℓ => (hB ℓ hℓ).1.pos))).ne'⟩
  have hunit : IsUnit ((c : ℕ) : ZMod (Q * ∏ ℓ ∈ B, ℓ)) := (ZMod.isUnit_iff_coprime _ _).2 hcop
  obtain ⟨p, hpN, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit N
  have hmod : p ≡ c [MOD Q * ∏ ℓ ∈ B, ℓ] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hpc
  refine ⟨p, hp, hpN, ?_, fun ℓ hℓ => ?_⟩
  · exact (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmod).trans hc1
  · exact (Nat.ModEq.of_dvd ((Finset.dvd_prod_of_mem _ hℓ).trans (dvd_mul_left _ _)) hmod).trans (hc2 ℓ hℓ)

private theorem nextprime (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ≡ a [ZMOD q] ∧ p % 4 = 3 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 3 * q * g * ∏ p' ∈ S, p' → ¬ ℓ ∣ (p - 1) / 2 := by
  set Q := Nat.lcm q 8 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have h8Q : 8 ∣ Q := Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := Nat.dvd_lcm_left _ _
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
  -- a natural representative
  set a' : ℕ := (a % (Q : ℤ)).toNat with ha'
  have ha'eq : (a' : ℤ) = a % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQpos.ne'))
  have ha'mod : (a' : ℤ) ≡ a [ZMOD Q] := by rw [ha'eq]; exact Int.mod_modEq a Q
  have ha'cop : Nat.Coprime a' Q := by
    have h1 : Int.gcd (a' : ℤ) (Q : ℤ) = 1 := by
      rw [ha'eq, Int.gcd_emod]; exact haQ
    simpa [Int.gcd_natCast_natCast] using h1
  set B : Finset ℕ := (Nat.primeFactors (3 * q * g * ∏ p' ∈ S, p')).filter (fun ℓ => ¬ ℓ ∣ Q) with hB
  have hBp : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q := by
    intro ℓ hℓ
    rw [hB, Finset.mem_filter, Nat.mem_primeFactors] at hℓ
    exact ⟨hℓ.1.1, hℓ.2⟩
  have hr : ∀ ℓ ∈ B, Nat.Coprime 2 ℓ := by
    intro ℓ hℓ
    have hne : ℓ ≠ 2 := by
      rintro rfl
      exact (hBp 2 hℓ).2 (dvd_trans (by norm_num) h8Q)
    exact (Nat.coprime_primes Nat.prime_two (hBp ℓ hℓ).1).2 (Ne.symm hne)
  obtain ⟨p, hp, hpN, hpQ, hpB⟩ := dir_system Q hQpos a' ha'cop B hBp (fun _ => 2) hr N
  have hpa : (p : ℤ) ≡ a [ZMOD Q] := ((Int.natCast_modEq_iff).2 hpQ).trans ha'mod
  have hp4 : p % 4 = 3 := by
    have h4 : (p : ℤ) ≡ a [ZMOD 4] := Int.ModEq.of_dvd (by exact_mod_cast dvd_trans (by norm_num) h8Q) hpa
    have := h4.trans ha4
    unfold Int.ModEq at this
    omega
  refine ⟨p, hp, hpN, Int.ModEq.of_dvd (by exact_mod_cast hqQ) hpa, hp4, ?_⟩
  intro ℓ hℓ hℓd hdiv
  have hp1' : 1 ≤ p := hp.one_lt.le
  have hp1 : ℓ ∣ p - 1 := dvd_trans hdiv (Nat.div_dvd_of_dvd (by omega))
  have hpm1 : 1 ≡ p [MOD ℓ] := (Nat.modEq_iff_dvd' hp1').2 hp1
  by_cases hℓQ : ℓ ∣ Q
  · have hℓ2 : ℓ ∣ q * 8 := hℓQ.trans (Nat.lcm_dvd_mul q 8)
    rcases (Nat.Prime.dvd_mul hℓ).1 hℓ2 with hq1 | h8
    · by_cases hℓ2' : ℓ = 2
      · subst hℓ2'; omega
      · apply ha1 ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hq1, hq.ne'⟩) hℓ2'
        have h1 : (p : ℤ) ≡ a [ZMOD ℓ] := Int.ModEq.of_dvd (by exact_mod_cast hq1.trans hqQ) hpa
        have h2 : (1 : ℤ) ≡ (p : ℤ) [ZMOD ℓ] := by exact_mod_cast (Int.natCast_modEq_iff (a := 1) (b := p) (n := ℓ)).2 hpm1
        exact (Int.modEq_iff_dvd.1 (h2.trans h1))
    · have : ℓ = 2 := by
        have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 by simpa using h8))
        exact this
      subst this; omega
  · have hne : 3 * q * g * ∏ p' ∈ S, p' ≠ 0 := by
      have hg0 : 0 < g := hgodd.pos
      have hS0 : 0 < ∏ p' ∈ S, p' := Finset.prod_pos hS
      positivity
    have hℓB : ℓ ∈ B := by
      rw [hB, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hℓ, hℓd, hne⟩, hℓQ⟩
    have h2 := hpB ℓ hℓB
    have h3 : 1 ≡ 2 [MOD ℓ] := hpm1.trans h2
    have h4 : ℓ ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by norm_num)).1 h3
    have : ℓ ∣ 1 := by simpa using h4
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)


private lemma cop_small (m p : ℕ) (hp : p.Prime) (h0 : 0 < m) (hlt : m < p) : Nat.Coprime m p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem primes (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (n : ℕ) (as : ℕ → ℤ)
    (has : ∀ i < n, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ max 3 (max q g) < p ∧
        Nat.Coprime ((p - 1) / 2) (3 * q * g * ∏ p' ∈ S, p')) ∧
      ((∏ p ∈ S, p : ℕ) : ℤ) ≡ ∏ i ∈ Finset.range n, as i [ZMOD q] := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨S, hcard, hS, hmod⟩ := ih (fun i hi => has i (by omega))
    obtain ⟨ha, ha4, ha1⟩ := has n (by omega)
    have hSpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
    obtain ⟨p, hp, hpN, hpa, hp4, hpc⟩ := nextprime q g hq hgodd S hSpos (as n) ha ha4 ha1
      (max (max 3 (max q g)) (S.sup id))
    have hpN1 : max 3 (max q g) < p := lt_of_le_of_lt (le_max_left _ _) hpN
    have hpS : ∀ p' ∈ S, p' < p := by
      intro p' hp'
      have h1 : p' ≤ S.sup id := Finset.le_sup (f := id) hp'
      exact lt_of_le_of_lt (h1.trans (le_max_right _ _)) hpN
    have hpnot : p ∉ S := fun h => by have := hpS p h; omega
    have hp3 : 3 < p := lt_of_le_of_lt (le_max_left _ _) hpN1
    refine ⟨insert p S, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpnot, hcard]
    · have hprod : ∏ p' ∈ insert p S, p' = p * ∏ p' ∈ S, p' := Finset.prod_insert hpnot
      intro x hx
      rw [hprod]
      rcases Finset.mem_insert.1 hx with rfl | hxS
      · refine ⟨hp, hp4, hpN1, ?_⟩
        have hM0 : 0 < (x - 1) / 2 := by omega
        have hM1 : Nat.Coprime ((x - 1) / 2) (3 * q * g * ∏ p' ∈ S, p') := by
          apply Nat.Coprime.symm
          apply Nat.coprime_of_dvd
          intro k hk hkd hkM
          exact hpc k hk hkd hkM
        have hM2 : Nat.Coprime ((x - 1) / 2) x := cop_small _ _ hp hM0 (by omega)
        have : 3 * q * g * (x * ∏ p' ∈ S, p') = (3 * q * g * ∏ p' ∈ S, p') * x := by ring
        rw [this]
        exact Nat.Coprime.mul_right hM1 hM2
      · refine ⟨(hS x hxS).1, (hS x hxS).2.1, (hS x hxS).2.2.1, ?_⟩
        have hM0 : 0 < (x - 1) / 2 := by
          have := (hS x hxS).1.two_le; have := (hS x hxS).2.1; omega
        have hM2 : Nat.Coprime ((x - 1) / 2) p := cop_small _ _ hp hM0 (by
          have := hpS x hxS; omega)
        have : 3 * q * g * (p * ∏ p' ∈ S, p') = (3 * q * g * ∏ p' ∈ S, p') * p := by ring
        rw [this]
        exact Nat.Coprime.mul_right (hS x hxS).2.2.2 hM2
    · have hprod : ((∏ p' ∈ insert p S, p' : ℕ) : ℤ) = (p : ℤ) * ((∏ p' ∈ S, p' : ℕ) : ℤ) := by
        rw [Finset.prod_insert hpnot]; push_cast; ring
      rw [hprod, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range n, as i) (as n)]
      exact Int.ModEq.mul hpa hmod

end P257Y2

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246y_primes (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (n : ℕ) (as : ℕ → ℤ)
    (has : ∀ i < n, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ max 3 (max q g) < p ∧
        Nat.Coprime ((p - 1) / 2) (3 * q * g * ∏ p' ∈ S, p')) ∧
      ((∏ p ∈ S, p : ℕ) : ℤ) ≡ ∏ i ∈ Finset.range n, as i [ZMOD q] :=
  P257Y2.primes q g hq hgodd n as has
