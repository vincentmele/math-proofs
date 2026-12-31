/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_3_from_prop_4_1`, Prove2Me theorem 3e207d72-dfa5-57b9-b8d1-fd44f01b6d8e
  https://prove2.me/theorems/3e207d72-dfa5-57b9-b8d1-fd44f01b6d8e
Submission c05756db-a63b-437e-8f4e-4651b86ef8d8 by vincentmele,
  submitted 2026-12-28 01:33 UTC, accepted 2026-12-28 01:34 UTC.
Statement by vincentmele, published 2026-12-27 00:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_5_1_residue
import Theorems.Thm_LarsenShiftedCarmichael_seed_to_carmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246b_transfer

open LarsenShiftedCarmichael

private theorem p246b_mm_pos (a b : ℤ) (ha : a = 1 ∨ a = -1) (P : ℕ) (hP : AdmissibleMultiplier a b P) :
    0 < multModulus a P := by
  obtain ⟨hP0, -, -, hPr, -⟩ := hP
  by_cases hP1 : P = 1
  · subst hP1; simp [multModulus, lambdaA]
  · have hne : P.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
    obtain ⟨r, hr⟩ := hne
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr2 := hrp.two_le
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 (hPr r hr).2.symm
    have hdvd : ((r : ℤ) - a).natAbs ∣ lambdaA a P := by
      simp only [lambdaA, if_neg hP1]
      exact Finset.dvd_lcm (f := fun r : ℕ => ((r : ℤ) - a).natAbs) hr
    have hne0 : lambdaA a P ≠ 0 := by
      simp only [lambdaA, if_neg hP1]
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨x, hx, hx0⟩
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
      have := hxp.two_le
      simp only [Int.natAbs_eq_zero] at hx0
      rcases ha with rfl | rfl <;> omega
    have h2 : 2 ∣ ((r : ℤ) - a).natAbs := by omega
    have h3 : 2 ∣ lambdaA a P := h2.trans hdvd
    unfold multModulus
    have := Nat.pos_of_ne_zero hne0
    omega

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (a b : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : Odd b) (hP : ∃ P : ℕ, AdmissibleMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  obtain ⟨P, hP⟩ := hP
  have hMpos := p246b_mm_pos a b ha P hP
  obtain ⟨a₀, ha₀, ha₀4, ha₀g, hℓ⟩ := lemma_5_1_residue a b ha hb P hP
  have hPfull := hP
  obtain ⟨hP0, hPsq, hPodd, hPr, hPM, -, hnotE⟩ := hP
  -- P coprime to b
  have hPb : Nat.Coprime P b.natAbs := by
    apply Nat.coprime_of_dvd
    intro r hr hrP hrb
    have hmem : r ∈ P.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrP, hP0.ne'⟩
    exact (hPr r hmem).1 (Int.natCast_dvd.2 hrb)
  have hgbP : Int.gcd b P = 1 := by
    rw [Int.gcd_eq_natAbs]
    simpa [Nat.coprime_comm] using hPb
  -- a₀ is a unit modulo M, hence coprime to 4M
  have hcopMP : IsCoprime (multModulus a P : ℤ) (P : ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one.2 hPM).of_mul_right_right
  have hcopMb : IsCoprime (multModulus a P : ℤ) b :=
    (Int.isCoprime_iff_gcd_eq_one.2 hPM).of_mul_right_left
  have hUP : IsUnit ((P : ℤ) : ZMod (multModulus a P)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 hcopMP
  have hUb : IsUnit (b : ZMod (multModulus a P)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 hcopMb
  have hUa : IsUnit ((a₀ : ℤ) : ZMod (multModulus a P)) := by
    have h1 : IsUnit ((a₀ : ZMod (multModulus a P)) ^ 2) := by
      rw [ha₀]
      refine hUb.mul ?_
      have := ZMod.isUnit_inv hUP
      simpa using this
    exact (isUnit_pow_iff (by norm_num)).1 h1
  have hcopMa : IsCoprime (multModulus a P : ℤ) a₀ := (ZMod.coe_int_isUnit_iff_isCoprime _ _).1 hUa
  have ha₀odd : Odd a₀ := by
    have h1 : a₀ % 4 = (a + 2) % 4 := ha₀4
    rcases ha with rfl | rfl <;> exact Int.odd_iff.2 (by omega)
  have hcop4 : IsCoprime (4 : ℤ) a₀ := by
    have h1 : IsCoprime (2 : ℤ) a₀ := by
      obtain ⟨j, hj⟩ := ha₀odd
      exact ⟨-j, 1, by rw [hj]; ring⟩
    simpa using h1.pow_left (m := 2)
  have hga₀ : Int.gcd a₀ ((4 * multModulus a P : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_comm, ← Int.isCoprime_iff_gcd_eq_one]
    push_cast
    exact hcop4.mul_left hcopMa
  have hℓ4 : Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) % 4 = 2 := hℓ
  have hseed' := hseed a b P (4 * multModulus a P) a₀
    (Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P)))) ha hb hP0 hPodd hPsq hgbP hnotE
    (by omega) (⟨2 * multModulus a P, by ring⟩) hga₀ ha₀g (by omega) (by omega) (fun _ => hℓ4)
  refine p246b_transfer P hP0
    (fun y => {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ y ∧
      Nat.Coprime N (2 * b.natAbs * P * (4 * multModulus a P)) ∧
      N.primeFactors.card ≡ 2 [MOD Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P)))] ∧
      ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD ((4 * multModulus a P : ℕ) : ℤ)] ∧
        ((p : ℤ) - a) ∣ ((P : ℤ) * N - b)})
    (fun x => {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧ (n : ℝ) ≤ x})
    (fun ε hε => by simpa only [seedCount] using hseed' ε hε)
    (fun y N hN => hN.2.1) (fun x n hn => hn.2.2) ?_ ε hε
  intro y N hN hN1
  obtain ⟨hNsq, hNy, hNcop, hNω, hNp⟩ := hN
  obtain ⟨h1, h2⟩ := seed_to_carmichael a b ha hb P hPfull a₀ ha₀ ha₀4 ha₀g
    (4 * multModulus a P) rfl _ rfl N hN1 hNsq hNcop hNω hNp
  refine ⟨h1, h2, ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hNy (Nat.cast_nonneg _)
