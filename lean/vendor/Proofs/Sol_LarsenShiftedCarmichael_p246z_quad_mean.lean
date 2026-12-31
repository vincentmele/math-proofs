/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_quad_mean`, Prove2Me theorem 4c08ceb0-3e23-5211-bba0-1658d87e9c16
  https://prove2.me/theorems/4c08ceb0-3e23-5211-bba0-1658d87e9c16
Submission 745f8136-469a-410d-8675-4fe320df2bf0 by vincentmele,
  submitted 2026-12-30 02:20 UTC, accepted 2026-12-30 02:22 UTC.
Statement by vincentmele, published 2026-12-30 02:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_mean`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246z_jacobi_sum

/-!
for non-negative weights `w`,
`∑_{n ≤ Q, n odd} (∑_{B ∈ 𝔅} w_B J(B | n))² ≤ (Q + 1) ∑ w_B² + 4M² (∑ w_B)²`.
Expand the square. A diagonal term `w_B² J(B | n)²` is at most `w_B²`; for `B ≠ B'`,
`J(B | n) J(B' | n) = J(BB' | n)` and `p246z_jacobi_sum` bounds its sum over odd `n ≤ Q` by `4BB' ≤ 4M²`.
-/

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_mean (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (Q : ℕ) :
    ∑ n ∈ (Finset.range (Q + 1)).filter Odd, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 ≤
      ((Q : ℝ) + 1) * ∑ B ∈ 𝔅, w B ^ 2 + 4 * (M : ℝ) ^ 2 * (∑ B ∈ 𝔅, w B) ^ 2 := by
  set S := (Finset.range (Q + 1)).filter Odd with hS
  have hScard : (S.card : ℝ) ≤ (Q : ℝ) + 1 := by
    have : S.card ≤ Q + 1 := (card_filter_le _ _).trans (by rw [card_range])
    exact_mod_cast this
  set f : ℕ → ℕ → ℝ := fun B B' => ∑ n ∈ S, (jacobiSym (B : ℤ) n : ℝ) * (jacobiSym (B' : ℤ) n : ℝ) with hf
  have hexp : ∑ n ∈ S, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 =
      ∑ B ∈ 𝔅, ∑ B' ∈ 𝔅, w B * w B' * f B B' := by
    rw [hf]
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro B _
    rw [sum_comm]
    apply sum_congr rfl; intro B' _
    apply sum_congr rfl; intro n _
    ring
  have hM0 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by positivity
  have hbound : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅,
      f B B' ≤ (if B = B' then (Q : ℝ) + 1 else 0) + 4 * (M : ℝ) ^ 2 := by
    intro B hB B' hB'
    by_cases h : B = B'
    · rw [if_pos h, ← h, hf]
      simp only
      calc ∑ n ∈ S, (jacobiSym (B : ℤ) n : ℝ) * (jacobiSym (B : ℤ) n : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) := by
            apply sum_le_sum; intro n _
            rcases jacobiSym.trichotomy (B : ℤ) n with e | e | e <;> rw [e] <;> norm_num
        _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (Q : ℝ) + 1 := hScard
        _ ≤ (Q : ℝ) + 1 + 4 * (M : ℝ) ^ 2 := by linarith
    · rw [if_neg h, zero_add, hf]
      simp only
      have hmul : ∀ n, (jacobiSym (B : ℤ) n : ℝ) * (jacobiSym (B' : ℤ) n : ℝ) =
          (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ) := by
        intro n
        rw [Nat.cast_mul, jacobiSym.mul_left]; push_cast; ring
      rw [sum_congr rfl (fun n _ => hmul n)]
      have hj := LarsenShiftedCarmichael.p246z_jacobi_sum B B' (h𝔅 B hB).1 (h𝔅 B' hB').1 (h𝔅 B hB).2
        (h𝔅 B' hB').2 h Q
      have hBM : (B : ℝ) ≤ M := by exact_mod_cast hM B hB
      have hB'M : (B' : ℝ) ≤ M := by exact_mod_cast hM B' hB'
      have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      have hB'0 : (0 : ℝ) ≤ B' := Nat.cast_nonneg _
      have h4 : 4 * (B : ℝ) * B' ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
      calc ∑ n ∈ S, (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ) ≤ |∑ n ∈ S, (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ)| :=
            le_abs_self _
        _ ≤ 4 * B * B' := hj
        _ ≤ 4 * (M : ℝ) ^ 2 := h4
  rw [hexp]
  calc ∑ B ∈ 𝔅, ∑ B' ∈ 𝔅, w B * w B' * f B B'
      ≤ ∑ B ∈ 𝔅, ∑ B' ∈ 𝔅, w B * w B' * ((if B = B' then (Q : ℝ) + 1 else 0) + 4 * (M : ℝ) ^ 2) := by
        apply sum_le_sum; intro B hB; apply sum_le_sum; intro B' hB'
        exact mul_le_mul_of_nonneg_left (hbound B hB B' hB') (mul_nonneg (hw B hB) (hw B' hB'))
    _ = ∑ B ∈ 𝔅, (w B ^ 2 * ((Q : ℝ) + 1) + w B * (∑ B' ∈ 𝔅, w B') * (4 * (M : ℝ) ^ 2)) := by
        apply sum_congr rfl; intro B hB
        have e1 : ∀ B', w B * w B' * ((if B = B' then (Q : ℝ) + 1 else 0) + 4 * (M : ℝ) ^ 2) =
            (if B = B' then w B * w B' * ((Q : ℝ) + 1) else 0) + w B * w B' * (4 * (M : ℝ) ^ 2) := by
          intro B'; split_ifs <;> ring
        rw [sum_congr rfl (fun B' _ => e1 B'), sum_add_distrib,
          sum_ite_eq 𝔅 B (fun B' => w B * w B' * ((Q : ℝ) + 1)), if_pos hB, ← sum_mul, ← mul_sum]
        ring
    _ = ((Q : ℝ) + 1) * ∑ B ∈ 𝔅, w B ^ 2 + 4 * (M : ℝ) ^ 2 * (∑ B ∈ 𝔅, w B) ^ 2 := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]; ring
