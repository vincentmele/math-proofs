/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.carmichael_class_step`, Prove2Me theorem 4aceb4f8-b932-5769-8b00-5354c68adaa1
  https://prove2.me/theorems/4aceb4f8-b932-5769-8b00-5354c68adaa1
Submission 22375acf-5f63-4770-942c-6f3dfe42bf6d by vincentmele,
  submitted 2026-12-28 01:15 UTC, accepted 2026-12-28 01:16 UTC.
Statement by vincentmele, published 2026-12-27 18:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_carmichael_class_step`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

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

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_carmichael_class_step (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr : Int.gcd r m = 1) (p₀ : ℕ)
    (hp₀ : p₀.Prime) (hp₀m : m < p₀) (hp₀3 : 3 < p₀) (hp₀r : (p₀ : ℤ) ≡ r [ZMOD m])
    (q₀ : ℕ) (hq₀ : q₀ = Nat.lcm 4 (Nat.lcm m (p₀ - 1)))
    (N : ℕ) (hN₁ : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * p₀))
    (hNω : N.primeFactors.card ≡ 2 [MOD 2])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ (q₀ : ℤ) - 1 [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((p₀ : ℤ) * N - 1)) :
    ABCarmichael.IsABCarmichael 1 1 (p₀ * N) ∧ ((p₀ * N : ℕ) : ℤ) ≡ r [ZMOD m] := by
  have hp0 : 0 < p₀ := hp₀.pos
  have hN0 : N ≠ 0 := hNsq.ne_zero
  have hNp₀ : Nat.Coprime N p₀ := (Nat.coprime_mul_iff_right.1 hNcop).2
  have hωeven : Even N.primeFactors.card := by
    unfold Nat.ModEq at hNω
    rw [Nat.even_iff]; simpa using hNω
  have hω0 : N.primeFactors.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    rcases h with h | h
    · exact hN0 h
    · exact hN₁ h
  have hω2 : 2 ≤ N.primeFactors.card := by
    obtain ⟨k, hk⟩ := hωeven; omega
  -- N ≡ 1 modulo q₀
  have hNq : (N : ZMod q₀) = 1 := by
    have h1 := p246b_prod_cast q₀ ((q₀ : ℤ) - 1) N hNsq (fun p hp => (hNp p hp).1)
    rw [h1]
    have h2 : (((q₀ : ℤ) - 1 : ℤ) : ZMod q₀) = -1 := by simp
    rw [h2, hωeven.neg_one_pow]
  have hN1 : (q₀ : ℤ) ∣ (N : ℤ) - 1 := by
    have : ((N : ℤ) : ZMod q₀) = ((1 : ℤ) : ZMod q₀) := by simpa using hNq
    exact Int.modEq_iff_dvd.1 ((ZMod.intCast_eq_intCast_iff _ _ q₀).1 this).symm
  have hdq : p₀ - 1 ∣ q₀ := by
    rw [hq₀]; exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  have hmq : m ∣ q₀ := by
    rw [hq₀]; exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  have hp1 : (((p₀ - 1 : ℕ)) : ℤ) = (p₀ : ℤ) - 1 := by
    have : 1 ≤ p₀ := hp0; push_cast [Nat.cast_sub this]; ring
  have hd1 : ((p₀ : ℤ) - 1) ∣ (N : ℤ) - 1 := by
    rw [← hp1]; exact (Int.natCast_dvd_natCast.2 hdq).trans hN1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : 2 ≤ N := by omega
    calc 1 < N := by omega
      _ ≤ p₀ * N := Nat.le_mul_of_pos_left _ hp0
  · intro hprime
    have h1 : N.primeFactors ⊆ (p₀ * N).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_left N p₀) (Nat.mul_ne_zero hp0.ne' hN0)
    rw [hprime.primeFactors] at h1
    have := Finset.card_le_card h1
    simp at this
    omega
  · exact Nat.squarefree_mul_iff.2 ⟨hNp₀.symm, hp₀.squarefree, hNsq⟩
  · have : 1 < p₀ * N := by
      have : 2 ≤ N := by omega
      calc 1 < N := by omega
        _ ≤ p₀ * N := Nat.le_mul_of_pos_left _ hp0
    intro h
    have h' : ((p₀ * N : ℕ) : ℤ) = 1 := h
    omega
  · rw [Nat.primeFactors_mul hp0.ne' hN0]
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [hp₀.primeFactors, Finset.mem_singleton] at hp
      subst hp
      have h2 : ((p * N : ℕ) : ℤ) - 1 = (p : ℤ) * ((N : ℤ) - 1) + ((p : ℤ) - 1) := by push_cast; ring
      show ((p : ℤ) - 1) ∣ ((p * N : ℕ) : ℤ) - 1
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right hd1 _) dvd_rfl
    · have h1 := (hNp p hp).2
      have h2 : ((p₀ : ℤ) * N - 1) = ((p₀ * N : ℕ) : ℤ) - 1 := by push_cast; ring
      rwa [h2] at h1
  · have h1 : (N : ℤ) ≡ 1 [ZMOD m] :=
      (Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 hmq).trans hN1)).symm
    have h2 := h1.mul_left (p₀ : ℤ)
    push_cast
    exact (h2.trans (by simpa using Int.ModEq.refl (p₀ : ℤ))).trans hp₀r
