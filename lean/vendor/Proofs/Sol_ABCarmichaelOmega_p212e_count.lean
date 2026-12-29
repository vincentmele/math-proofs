/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_count`, Prove2Me theorem d1506d05-1760-55f3-9c85-b9d0380c2a46
  https://prove2.me/theorems/d1506d05-1760-55f3-9c85-b9d0380c2a46
Submission 1118be16-d90d-4614-8e9f-d8aebe6654cb by vincentmele,
  submitted 2026-12-25 01:03 UTC, accepted 2026-12-25 01:03 UTC.
Statement by vincentmele, published 2026-12-25 00:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p212e_count_main (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (g : ℤ) (R : ℕ) (hRk : k ≤ R) (p : ℝ) (hp : p ≤ subsetProductSizeProb P' qs ρ L g R) :
    p * 2 ^ k * (ρ⁻¹) ^ (R - k) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L) = (g : ZMod L) ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) := by
  classical
  set S := (P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L) = (g : ZMod L) ∧
          BK.1.card + BK.2.card = R) with hS
  have h1 : subsetProductSizeProb P' qs ρ L g R =
      ∑ BK ∈ S, ρ ^ BK.1.card * (1 - ρ) ^ (P'.card - BK.1.card) * (1 / 2 : ℝ) ^ k := by
    unfold subsetProductSizeProb
    rw [hS, Finset.sum_filter, Finset.sum_product]
    all_goals try rfl
  have h2 : ∀ BK ∈ S, ρ ^ BK.1.card * (1 - ρ) ^ (P'.card - BK.1.card) * (1 / 2 : ℝ) ^ k ≤
      ρ ^ (R - k) * (1 / 2 : ℝ) ^ k := by
    intro BK hBK
    rw [hS, Finset.mem_filter] at hBK
    have hcard : BK.2.card ≤ k := by
      simpa using Finset.card_le_univ BK.2
    have hB : R - k ≤ BK.1.card := by omega
    have hρpow : ρ ^ BK.1.card ≤ ρ ^ (R - k) := pow_le_pow_of_le_one hρ0.le hρ1 hB
    have h1ρ : (1 - ρ) ^ (P'.card - BK.1.card) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hA : 0 ≤ ρ ^ BK.1.card := by positivity
    calc ρ ^ BK.1.card * (1 - ρ) ^ (P'.card - BK.1.card) * (1 / 2 : ℝ) ^ k
        ≤ ρ ^ BK.1.card * 1 * (1 / 2 : ℝ) ^ k := by gcongr
      _ ≤ ρ ^ (R - k) * (1 / 2 : ℝ) ^ k := by rw [mul_one]; gcongr
  have h3 := Finset.sum_le_card_nsmul S _ _ h2
  rw [nsmul_eq_mul] at h3
  have h4 : p ≤ (S.card : ℝ) * (ρ ^ (R - k) * (1 / 2 : ℝ) ^ k) := by
    rw [h1] at hp; exact hp.trans h3
  have hρpos : 0 < ρ ^ (R - k) := by positivity
  have hid : ρ ^ (R - k) * (ρ⁻¹) ^ (R - k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
  have hid2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc p * 2 ^ k * (ρ⁻¹) ^ (R - k)
      ≤ ((S.card : ℝ) * (ρ ^ (R - k) * (1 / 2 : ℝ) ^ k)) * 2 ^ k * (ρ⁻¹) ^ (R - k) := by
        gcongr
    _ = S.card * ((ρ ^ (R - k) * (ρ⁻¹) ^ (R - k)) * ((1 / 2 : ℝ) ^ k * 2 ^ k)) := by ring
    _ = S.card := by rw [hid, hid2, one_mul, mul_one]

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (g : ℤ) (R : ℕ) (hRk : k ≤ R) (p : ℝ) (hp : p ≤ subsetProductSizeProb P' qs ρ L g R) :
    p * 2 ^ k * (ρ⁻¹) ^ (R - k) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L) = (g : ZMod L) ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) :=
  p212e_count_main P' qs ρ hρ0 hρ1 L g R hRk p hp
