/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.seed_to_carmichael_sq`, Prove2Me theorem 27048dc6-1afd-5c7c-abaf-c759720b9ee9
  https://prove2.me/theorems/27048dc6-1afd-5c7c-abaf-c759720b9ee9
Submission b169b9bf-01fa-44ee-be75-5dd2f462f259 by vincentmele,
  submitted 2026-12-30 18:11 UTC, accepted 2026-12-30 18:12 UTC.
Statement by vincentmele, published 2026-12-30 17:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_seed_to_carmichael_sq`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

namespace LarsenShiftedCarmichael

private theorem p246b_pow_modEq {M : Type*} [Monoid M] (x : M) {n m : ℕ} (h : n ≡ m [MOD orderOf x]) :
    x ^ n = x ^ m := by
  calc x ^ n = x ^ (n % orderOf x) := (pow_mod_orderOf x n).symm
    _ = x ^ (m % orderOf x) := by rw [show n % orderOf x = m % orderOf x from h]
    _ = x ^ m := pow_mod_orderOf x m

private theorem p246b_prod_cast (q : ℕ) (c : ℤ) (N : ℕ) (hsq : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ c [ZMOD q]) :
    (N : ZMod q) = (c : ZMod q) ^ N.primeFactors.card := by
  have hN : (N : ZMod q) = ((∏ p ∈ N.primeFactors, p : ℕ) : ZMod q) := by
    rw [Nat.prod_primeFactors_of_squarefree hsq]
  rw [hN, Nat.cast_prod]
  calc ∏ p ∈ N.primeFactors, ((p : ℕ) : ZMod q) = ∏ p ∈ N.primeFactors, (c : ZMod q) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have := (ZMod.intCast_eq_intCast_iff _ _ q).2 (h p hp)
        simpa using this
    _ = _ := by rw [Finset.prod_const]


end LarsenShiftedCarmichael

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_seed_to_carmichael_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : SquareMultiplier a b P) (a₀ : ℤ)
    (ha₀ : (a₀ : ZMod (multModulus a P)) ^ 2 =
      (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)
    (ha₀4 : a₀ ≡ a + 2 [ZMOD 4]) (ha₀g : Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2)
    (q₀ : ℕ) (hq₀ : q₀ = 4 * multModulus a P)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ = Nat.lcm 2 (orderOf (a₀ : ZMod q₀)))
    (N : ℕ) (hN₁ : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * b.natAbs * P * q₀))
    (hNω : N.primeFactors.card ≡ 2 [MOD ℓ₀])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - a) ∣ ((P : ℤ) * N - b)) :
    ABCarmichael.IsABCarmichael a b (P * N) ∧ Nat.Coprime (P * N) (2 * b).natAbs := by
  obtain ⟨hP0, hPsq, hPodd, hPr, hPM, -, -⟩ := hP
  -- for a prime r ∣ P: r - a = 2k with k odd, k ∣ M
  have hr_div : ∀ r ∈ P.primeFactors, ∃ k : ℤ, Odd k ∧ ((r : ℤ) - a) = 2 * k ∧
      k ∣ (multModulus a P : ℤ) := by
    intro r hr
    have hP1 : P ≠ 1 := by
      rintro rfl
      simp at hr
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 (hPr r hr).2.symm
    have hdvd : ((r : ℤ) - a).natAbs ∣ lambdaA a P := by
      simp only [lambdaA, if_neg hP1]
      exact Finset.dvd_lcm (f := fun r : ℕ => ((r : ℤ) - a).natAbs) hr
    have hdvd' : ((r : ℤ) - a) ∣ (lambdaA a P : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 hdvd)
    have h2k : ((r : ℤ) - a) = 2 * (2 * t + 1) := by linarith
    rw [h2k] at hdvd'
    obtain ⟨c, hc⟩ := hdvd'
    have h2 : 2 ∣ lambdaA a P := by
      have : (2 : ℤ) ∣ (lambdaA a P : ℤ) := ⟨(2 * t + 1) * c, by rw [hc]; ring⟩
      exact_mod_cast this
    have hlam : (lambdaA a P : ℤ) = 2 * (multModulus a P : ℤ) := by
      unfold multModulus; omega
    refine ⟨2 * t + 1, ⟨t, rfl⟩, h2k, ?_⟩
    have h3 : 2 * (2 * t + 1) ∣ 2 * (multModulus a P : ℤ) := ⟨c, by rw [← hlam]; exact hc⟩
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h3
  simp only [Nat.coprime_mul_iff_right] at hNcop
  obtain ⟨⟨⟨hN2, hNb⟩, hNP⟩, -⟩ := hNcop
  have hN0 : N ≠ 0 := hNsq.ne_zero
  have hNodd : Odd N := Nat.coprime_two_right.1 hN2
  have hn_odd : Odd (P * N) := hPodd.mul hNodd
  have hωeven : Even N.primeFactors.card := by
    have h2 : 2 ∣ ℓ₀ := by rw [hℓ₀]; exact Nat.dvd_lcm_left _ _
    have h3 := Nat.ModEq.of_dvd h2 hNω
    unfold Nat.ModEq at h3
    rw [Nat.even_iff]; simpa using h3
  have hω0 : N.primeFactors.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    rcases h with h | h
    · exact hN0 h
    · exact hN₁ h
  have hω2 : 2 ≤ N.primeFactors.card := by
    obtain ⟨k, hk⟩ := hωeven; omega
  have hPb : Nat.Coprime P b.natAbs := by
    apply Nat.coprime_of_dvd
    intro r hr hrP hrb
    have hmem : r ∈ P.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrP, hP0.ne'⟩
    exact (hPr r hmem).1 (Int.natCast_dvd.2 hrb)
  have hP2 : Nat.Coprime P 2 := Nat.coprime_two_right.2 hPodd
  have hcop : Nat.Coprime (P * N) (2 * b).natAbs := by
    rw [Int.natAbs_mul, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hP2, hPb⟩, hN2, hNb⟩
  have hnb : ((P * N : ℕ) : ℤ) ≠ b := by
    intro h
    have h1 : (N : ℤ) ∣ ((P * N : ℕ) : ℤ) := ⟨P, by push_cast; ring⟩
    rw [h] at h1
    exact hN₁ (Nat.Coprime.eq_one_of_dvd hNb (Int.natCast_dvd.1 h1))
  generalize hM : multModulus a P = M at ha₀ hPM hq₀ ha₀g hr_div
  subst hq₀
  have hcopMP : Nat.Coprime P M := by
    have h1 : IsCoprime (M : ℤ) (b * P) := Int.isCoprime_iff_gcd_eq_one.2 hPM
    exact (Nat.isCoprime_iff_coprime.1 (IsCoprime.of_mul_right_right h1)).symm
  have hNq : (N : ZMod (4 * M)) = (a₀ : ZMod (4 * M)) ^ 2 := by
    rw [p246b_prod_cast (4 * M) a₀ N hNsq (fun p hp => (hNp p hp).1)]
    apply p246b_pow_modEq
    have h2 : orderOf (a₀ : ZMod (4 * M)) ∣ ℓ₀ := by rw [hℓ₀]; exact Nat.dvd_lcm_right _ _
    exact Nat.ModEq.of_dvd h2 hNω
  have hNM : (N : ZMod M) = (a₀ : ZMod M) ^ 2 := by
    have h1 := congrArg (ZMod.castHom (dvd_mul_left M 4) (ZMod M)) hNq
    simpa using h1
  have hnM : ((P : ZMod M) * (N : ZMod M)) = (b : ZMod M) := by
    rw [hNM, ha₀]
    calc (P : ZMod M) * ((b : ZMod M) * (P : ZMod M)⁻¹) = (b : ZMod M) * ((P : ZMod M) * (P : ZMod M)⁻¹) := by
          ring
      _ = b := by rw [ZMod.coe_mul_inv_eq_one P hcopMP, mul_one]
  have hMdiv : (M : ℤ) ∣ ((P * N : ℕ) : ℤ) - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hnM, sub_self]
  have hev : (2 : ℤ) ∣ ((P * N : ℕ) : ℤ) - b := by
    have := (hn_odd.natCast (R := ℤ)).sub_odd hb
    exact even_iff_two_dvd.1 this
  refine ⟨⟨?_, ?_, ?_, hnb, ?_⟩, hcop⟩
  · have : 2 ≤ N := by omega
    calc 1 < N := by omega
      _ ≤ P * N := Nat.le_mul_of_pos_left _ hP0
  · intro hprime
    have h1 : N.primeFactors ⊆ (P * N).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_left N P) (Nat.mul_ne_zero hP0.ne' hN0)
    rw [hprime.primeFactors] at h1
    have := Finset.card_le_card h1
    simp at this
    omega
  · exact Nat.squarefree_mul_iff.2 ⟨hNP.symm, hPsq, hNsq⟩
  · rw [Nat.primeFactors_mul hP0.ne' hN0]
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨k, hkodd, hk2, hkM⟩ := hr_div p hp
      rw [hk2]
      obtain ⟨j, hj⟩ := hkodd
      have hcop2 : IsCoprime (2 : ℤ) k := ⟨-j, 1, by rw [hj]; ring⟩
      exact hcop2.mul_dvd hev (hkM.trans hMdiv)
    · have h1 := (hNp p hp).2
      have h2 : ((P : ℤ) * N - b) = ((P * N : ℕ) : ℤ) - b := by push_cast; ring
      rwa [h2] at h1
