/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.residue_sq_four`, Prove2Me theorem 3e862f75-8083-550a-bd93-1721e1d87d0d
  https://prove2.me/theorems/3e862f75-8083-550a-bd93-1721e1d87d0d
Submission 47f3e4c1-640d-4d8b-a80e-796aea59cbd0 by vincentmele,
  submitted 2026-12-30 22:26 UTC, accepted 2026-12-30 22:27 UTC.
Statement by vincentmele, published 2026-12-30 22:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 22:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_residue_sq_four`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

namespace QR4

/-- If `a₀² = u` in `ℤ/M` and the order of `u` is not odd, then `4 ∣ lcm(2, ord_{4M} a₀)`. -/
private lemma key (M : ℕ) (a₀ : ℤ) (u : ZMod M) (ha₀ : (a₀ : ZMod M) ^ 2 = u)
    (hodd : ¬ Odd (orderOf u)) : 4 ∣ Nat.lcm 2 (orderOf (a₀ : ZMod (4 * M))) := by
  set K := orderOf (a₀ : ZMod (4 * M)) with hK
  rcases Nat.eq_zero_or_pos K with h0 | hKpos
  · rw [h0, Nat.lcm_zero_right]; exact dvd_zero 4
  · have hdvdM : M ∣ 4 * M := dvd_mul_left M 4
    have hf : (ZMod.castHom hdvdM (ZMod M)) (a₀ : ZMod (4 * M)) = (a₀ : ZMod M) := map_intCast _ a₀
    have ho : orderOf (a₀ : ZMod M) ∣ K := by
      rw [← hf]; exact orderOf_map_dvd _ _
    set o := orderOf (a₀ : ZMod M) with ho_def
    have hopos : 0 < o := Nat.pos_of_dvd_of_pos ho hKpos
    have hsq : orderOf u = o / Nat.gcd o 2 := by
      rw [← ha₀]; exact orderOf_pow' _ (by norm_num)
    have hoeven : Even o := by
      by_contra hne
      have hodd' : Odd o := Nat.not_even_iff_odd.mp hne
      have hg : Nat.gcd o 2 = 1 := Nat.coprime_two_right.mpr hodd'
      rw [hg, Nat.div_one] at hsq
      exact hodd (hsq ▸ hodd')
    obtain ⟨k, hk⟩ := hoeven
    have hg : Nat.gcd o 2 = 2 := Nat.gcd_eq_right ⟨k, by omega⟩
    rw [hg] at hsq
    have hu : orderOf u = k := by rw [hsq, hk]; omega
    have hkeven : Even k := by
      rw [← hu]; exact Nat.not_odd_iff_even.mp hodd
    obtain ⟨j, hj⟩ := hkeven
    have h4o : 4 ∣ o := ⟨j, by omega⟩
    exact (h4o.trans ho).trans (Nat.dvd_lcm_right 2 K)

end QR4

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_residue_sq_four (a b : ℤ) (P : ℕ) (hM : 0 < multModulus a P) (a₀ : ℤ)
    (ha₀ : (a₀ : ZMod (multModulus a P)) ^ 2 =
      (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)
    (hodd : ¬ Odd (orderOf ((b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹))) :
    4 ∣ Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) :=
  QR4.key _ a₀ _ ha₀ hodd
