/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246a_lc_prime`, Prove2Me theorem 4c3f41eb-dc30-5afe-ab3b-6fc322fc8f89
  https://prove2.me/theorems/4c3f41eb-dc30-5afe-ab3b-6fc322fc8f89
Submission 1ac55b49-52ab-48b5-bf44-3c8a20401728 by vincentmele,
  submitted 2026-12-30 19:24 UTC, accepted 2026-12-30 19:26 UTC.
Statement by vincentmele, published 2026-12-30 19:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_prime`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

private lemma prime_dvd_q' (q ℓ : ℕ) (hℓ : ℓ.Prime) (hℓQ : ℓ ∣ Nat.lcm q 4) (h2 : ℓ ≠ 2) : ℓ ∣ q := by
  have hpq : ℓ ∣ q * 4 := dvd_trans hℓQ (Nat.lcm_dvd_mul q 4)
  rcases hℓ.dvd_mul.1 hpq with h | h
  · exact h
  · exfalso
    have hp4' : ℓ ∣ 2 ^ 2 := by simpa using h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow hp4'))

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_prime (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a₁ : ℤ)
    (ha : Int.gcd a₁ (Nat.lcm q 4) = 1) (ha4 : a₁ ≡ 1 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a₁ + 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ≡ a₁ [ZMOD (Nat.lcm q 4 : ℕ)] ∧ p % 4 = 1 ∧
      Nat.Coprime ((p + 1) / 2) (3 * q * g * p) := by
  classical
  set Q := Nat.lcm q 4 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have h4Q : 4 ∣ Q := Nat.dvd_lcm_right _ _
  set S := (3 * g).primeFactors.filter (fun ℓ => ¬ ℓ ∣ Q) with hS
  set R : ℕ := ∏ ℓ ∈ S, ℓ with hR
  have hSp : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ Q ∧ ℓ ∣ 3 * g := by
    intro ℓ hℓ
    have h := Finset.mem_filter.1 hℓ
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2, Nat.dvd_of_mem_primeFactors h.1⟩
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.2 fun ℓ hℓ => (hSp ℓ hℓ).1.ne_zero
  have hcop : Nat.Coprime Q R := by
    refine Nat.Coprime.prod_right fun ℓ hℓ => ?_
    exact ((Nat.Prime.coprime_iff_not_dvd (hSp ℓ hℓ).1).2 (hSp ℓ hℓ).2.1).symm
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  haveI : NeZero R := ⟨hR0⟩
  haveI : NeZero (Q * R) := ⟨mul_ne_zero hQpos.ne' hR0⟩
  let e := ZMod.chineseRemainder hcop
  have hunitQ : IsUnit ((a₁ : ℤ) : ZMod Q) := by
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 ha
    refine isUnit_iff_exists_inv.2 ⟨((u : ℤ) : ZMod Q), ?_⟩
    have := congrArg (fun z : ℤ => (z : ZMod Q)) huv
    simp at this
    simpa [mul_comm] using this
  have hunit : IsUnit (((a₁ : ℤ) : ZMod Q), (1 : ZMod R)) := Prod.isUnit_iff.2 ⟨hunitQ, isUnit_one⟩
  have hau : IsUnit (e.symm (((a₁ : ℤ) : ZMod Q), (1 : ZMod R))) := hunit.map e.symm
  obtain ⟨p, hpN, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hau (N + 1)
  have hpe : e (p : ZMod (Q * R)) = (((a₁ : ℤ) : ZMod Q), (1 : ZMod R)) := by
    rw [hpa]; exact e.apply_symm_apply _
  have h2 := hpe.symm.trans (map_natCast e p)
  have hpQ : ((a₁ : ℤ) : ZMod Q) = (p : ZMod Q) := congrArg Prod.fst h2
  have hpR : (1 : ZMod R) = (p : ZMod R) := congrArg Prod.snd h2
  have hpa1 : (p : ℤ) ≡ a₁ [ZMOD Q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hpQ.symm
  have hp4 : p % 4 = 1 := by
    have h := (Int.ModEq.of_dvd (by exact_mod_cast h4Q) hpa1).trans ha4
    unfold Int.ModEq at h; omega
  have hpmod : ∀ ℓ ∈ S, p % ℓ = 1 := by
    intro ℓ hℓ
    have hℓR : ℓ ∣ R := Finset.dvd_prod_of_mem _ hℓ
    have h3 : (p : ZMod ℓ) = 1 := by
      have := congrArg (ZMod.castHom hℓR (ZMod ℓ)) hpR.symm
      rw [map_natCast, map_one] at this
      exact this
    have h4 := (ZMod.natCast_eq_natCast_iff' p 1 ℓ).1 (by simpa using h3)
    rw [h4]; exact Nat.mod_eq_of_lt (Nat.Prime.one_lt (hSp ℓ hℓ).1)
  refine ⟨p, hp, by omega, hpa1, hp4, ?_⟩
  -- coprimality
  apply Nat.coprime_of_dvd
  intro ℓ hℓ hℓn hℓd
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    have : 2 ∣ (p + 1) / 2 := hℓn
    omega
  have hℓp1 : ℓ ∣ p + 1 := hℓn.trans (Nat.div_dvd_of_dvd (by omega))
  have hodd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with h | h
    · exact absurd h hℓ2
    · exact h
  rcases (Nat.Prime.dvd_mul hℓ).1 hℓd with h1 | hℓp
  · rcases (Nat.Prime.dvd_mul hℓ).1 h1 with h2 | hℓg
    · rcases (Nat.Prime.dvd_mul hℓ).1 h2 with h3 | hℓq
      · -- ℓ = 3
        have h33 : ℓ = 3 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).1 h3
        subst h33
        by_cases h3Q : 3 ∣ Q
        · have h3q : 3 ∣ q := prime_dvd_q' q 3 Nat.prime_three h3Q (by norm_num)
          apply ha1 3 (Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3q, hq.ne'⟩) (by norm_num)
          have h5 : (3 : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hℓp1
          have h6 : (3 : ℤ) ∣ a₁ - p := Int.modEq_iff_dvd.1 (Int.ModEq.of_dvd (by exact_mod_cast h3Q) hpa1)
          have e1 : a₁ + 1 = ((p : ℤ) + 1) + (a₁ - p) := by ring
          rw [e1]; exact dvd_add h5 h6
        · have hmem : 3 ∈ S := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2
            ⟨Nat.prime_three, dvd_mul_right 3 g, (Nat.mul_pos (by norm_num) hgodd.pos).ne'⟩, h3Q⟩
          have := hpmod 3 hmem
          omega
      · -- ℓ ∣ q
        apply ha1 ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hℓq, hq.ne'⟩) hℓ2
        have h5 : (ℓ : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hℓp1
        have h6 : (ℓ : ℤ) ∣ a₁ - p :=
          Int.modEq_iff_dvd.1 (Int.ModEq.of_dvd (by exact_mod_cast hℓq.trans (Nat.dvd_lcm_left q 4)) hpa1)
        have e1 : a₁ + 1 = ((p : ℤ) + 1) + (a₁ - p) := by ring
        rw [e1]; exact dvd_add h5 h6
    · -- ℓ ∣ g
      by_cases hℓQ : ℓ ∣ Q
      · have hℓq : ℓ ∣ q := prime_dvd_q' q ℓ hℓ hℓQ hℓ2
        apply ha1 ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hℓq, hq.ne'⟩) hℓ2
        have h5 : (ℓ : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hℓp1
        have h6 : (ℓ : ℤ) ∣ a₁ - p := Int.modEq_iff_dvd.1 (Int.ModEq.of_dvd (by exact_mod_cast hℓQ) hpa1)
        have e1 : a₁ + 1 = ((p : ℤ) + 1) + (a₁ - p) := by ring
        rw [e1]; exact dvd_add h5 h6
      · have hmem : ℓ ∈ S := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2
          ⟨hℓ, dvd_mul_of_dvd_right hℓg 3, (Nat.mul_pos (by norm_num) hgodd.pos).ne'⟩, hℓQ⟩
        have h7 := hpmod ℓ hmem
        have h8 : (p + 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd hℓp1
        have h9 : (p + 1) % ℓ = 2 % ℓ := by
          have h1' : 1 % ℓ = 1 := Nat.mod_eq_of_lt hℓ.one_lt
          rw [Nat.add_mod, h7, h1']
        have h2le := hℓ.two_le
        rw [h9, Nat.mod_eq_of_lt (by omega : 2 < ℓ)] at h8
        omega
  · -- ℓ ∣ p
    have : ℓ ∣ 1 := by
      have := Nat.dvd_sub hℓp1 hℓp
      simpa using this
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)
