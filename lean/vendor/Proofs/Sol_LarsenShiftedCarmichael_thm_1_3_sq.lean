/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_3_sq`, Prove2Me theorem ce8f2ad8-4e79-516b-bc04-736e25926d18
  https://prove2.me/theorems/ce8f2ad8-4e79-516b-bc04-736e25926d18
Submission 3f2e4f7c-a3cd-4ca9-a242-41a414a35d66 by vincentmele,
  submitted 2026-12-30 18:13 UTC, accepted 2026-12-30 18:15 UTC.
Statement by vincentmele, published 2026-12-30 17:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_sq`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_residue_sq
import Theorems.Thm_LarsenShiftedCarmichael_seed_to_carmichael_sq
import Theorems.Thm_LarsenShiftedCarmichael_p246b_transfer
import Theorems.Thm_LarsenShiftedCarmichael_p246f_general

open LarsenShiftedCarmichael

private theorem p246j_mm_pos (a b : ℤ) (ha : a = 1 ∨ a = -1) (P : ℕ) (hP : SquareMultiplier a b P) :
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

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hP : ∃ P : ℕ, SquareMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  obtain ⟨P, hP⟩ := hP
  have hMpos := p246j_mm_pos a b ha P hP
  obtain ⟨a₀, ha₀, ha₀4, ha₀g, hga₀⟩ := residue_sq a b ha hb P hP
  have hPfull := hP
  obtain ⟨hP0, hPsq, hPodd, hPr, hPM, -, hnotE⟩ := hP
  have hPb : Nat.Coprime P b.natAbs := by
    apply Nat.coprime_of_dvd
    intro r hr hrP hrb
    have hmem : r ∈ P.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrP, hP0.ne'⟩
    exact (hPr r hmem).1 (Int.natCast_dvd.2 hrb)
  have hgbP : Int.gcd b P = 1 := by
    rw [Int.gcd_eq_natAbs]
    simpa [Nat.coprime_comm] using hPb
  -- positivity of ℓ₀
  haveI : NeZero (4 * multModulus a P) := ⟨by omega⟩
  have hUx : IsUnit (((a₀ : ℤ) : ZMod (4 * multModulus a P))) := by
    refine (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 ?_
    have := Int.isCoprime_iff_gcd_eq_one.2 hga₀
    simpa using this.symm
  have hfo : IsOfFinOrder ((a₀ : ℤ) : ZMod (4 * multModulus a P)) := by
    obtain ⟨u, hu⟩ := hUx
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.totient (4 * multModulus a P),
      Nat.totient_pos.2 (by omega), ?_⟩
    rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  have hℓpos : 0 < Nat.lcm 2 (orderOf ((a₀ : ℤ) : ZMod (4 * multModulus a P))) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by norm_num) hfo.orderOf_pos.ne')
  have hseed' := fun (ε : ℝ) (hε : 0 < ε) => p246f_general a b P (4 * multModulus a P) a₀
    (Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P)))) ha hb hP0 hPodd hPsq hgbP hnotE
    (by omega) (⟨2 * multModulus a P, by ring⟩) hga₀ ha₀g hℓpos
    (fun _ => even_iff_two_dvd.2 (Nat.dvd_lcm_left _ _)) ε hε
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
  obtain ⟨h1, h2⟩ := seed_to_carmichael_sq a b ha hb P hPfull a₀ ha₀ ha₀4 ha₀g
    (4 * multModulus a P) rfl _ rfl N hN1 hNsq hNcop hNω hNp
  refine ⟨h1, h2, ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hNy (Nat.cast_nonneg _)
