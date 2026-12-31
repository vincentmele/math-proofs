/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_window`, Prove2Me theorem 3f12cbbd-d537-5d36-9ca0-fa170ae00724
  https://prove2.me/theorems/3f12cbbd-d537-5d36-9ca0-fa170ae00724
Submission c3699599-1e4a-42e7-8dca-ed52cef49d1f by vincentmele,
  submitted 2026-12-30 02:17 UTC, accepted 2026-12-30 02:19 UTC.
Statement by vincentmele, published 2026-12-30 02:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_window`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_MertensTheorems_mertens_second

/-!
# The primes in `(x^ι, x^{5ι/4}]`

By Mertens' second theorem with error `O(1/log n)`, `Σ_{x^ι < p ≤ x^{5ι/4}} 1/p = log(log B / log a) + O(1/log a)`
with `a = ⌊x^ι⌋`, `B = ⌊x^{5ι/4}⌋`; and `log B / log a ≥ 5/4 − log 2 / log x^ι ≥ 1.24`, `log 1.24 ≥ 1 − 1/1.24 > 0.19`.
-/

namespace P246uWindow

open Finset

/-- Splitting the primes up to `B` at `a`. -/
private lemma split (a B : ℕ) (hab : a ≤ B) (A : ℝ) (hA : 0 ≤ A) (ha : a = ⌊A⌋₊) :
    ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (1 : ℝ) / p =
      ∑ p ∈ (Finset.range (a + 1)).filter Nat.Prime, (1 : ℝ) / p +
        ∑ p ∈ (Finset.Icc 1 B).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)), (1 : ℝ) / p := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (B + 1)).filter Nat.Prime) (fun p => p ≤ a)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, not_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h2.one_lt.le, by omega⟩, h2, ?_⟩
      rw [ha] at h3
      exact (Nat.floor_lt hA).1 h3
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨by omega, h3⟩, ?_⟩
      rw [ha]; exact (Nat.floor_lt hA).2 h4

end P246uWindow

open P246uWindow in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_window (ι : ℝ) (hι : 0 < ι) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 / 6 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x ^ (5 * ι / 4)⌋₊).filter (fun p : ℕ => p.Prime ∧ x ^ ι < (p : ℝ)),
        (1 : ℝ) / p := by
  obtain ⟨M, C, hC, hmert⟩ := MertensTheorems.mertens_second
  refine ⟨Real.exp ((100 + 100 * C) / ι), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (100 + 100 * C) / ι ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  set A := x ^ ι with hA
  have hApos : 0 < A := Real.rpow_pos_of_pos hx0 ι
  have hlogA : Real.log A = ι * Real.log x := Real.log_rpow hx0 ι
  have hlogA100 : 100 + 100 * C ≤ Real.log A := by
    rw [hlogA]; rw [div_le_iff₀ hι] at hlogx; linarith
  have hA2 : 2 ≤ A := by
    have : Real.log 2 < Real.log A := by
      have := Real.log_two_lt_d9; linarith
    exact le_of_lt ((Real.log_lt_log_iff (by norm_num) hApos).1 this)
  set a := ⌊A⌋₊ with ha
  set B := ⌊x ^ (5 * ι / 4)⌋₊ with hB
  have hX : x ^ (5 * ι / 4) = A ^ ((5 : ℝ) / 4) := by
    rw [hA, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hlogX : Real.log (x ^ (5 * ι / 4)) = (5 / 4) * Real.log A := by
    rw [hX, Real.log_rpow hApos]
  have hXpos : 0 < x ^ (5 * ι / 4) := Real.rpow_pos_of_pos hx0 _
  have hXA : A ≤ x ^ (5 * ι / 4) := by
    rw [hX]; exact Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  -- `a` and `B`
  have ha_le : (a : ℝ) ≤ A := Nat.floor_le hApos.le
  have ha_ge : A / 2 ≤ (a : ℝ) := by
    have := Nat.lt_floor_add_one A; linarith
  have hB_ge : x ^ (5 * ι / 4) / 2 ≤ (B : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ (5 * ι / 4)); linarith
  have ha2 : 1 ≤ (a : ℝ) := by linarith
  have ha2' : 2 ≤ a := by
    have : (2 : ℝ) ≤ a := by
      have h4 : (4 : ℝ) ≤ A := by
        have : Real.log 4 < Real.log A := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num); linarith
        exact le_of_lt ((Real.log_lt_log_iff (by norm_num) hApos).1 this)
      linarith
    exact_mod_cast this
  have hab : a ≤ B := by
    apply Nat.floor_le_floor; exact hXA
  have hB2 : 2 ≤ B := le_trans ha2' hab
  have hsplit := split a B hab A hApos.le ha
  have hmB := hmert B hB2
  have hma := hmert a ha2'
  -- the logarithms
  have hloga_le : Real.log a ≤ Real.log A := Real.log_le_log (by linarith) ha_le
  have hloga_ge : Real.log A - Real.log 2 ≤ Real.log a := by
    have := Real.log_le_log (by positivity) ha_ge
    rwa [Real.log_div hApos.ne' (by norm_num)] at this
  have hlogB_ge : (5 / 4) * Real.log A - Real.log 2 ≤ Real.log B := by
    have := Real.log_le_log (by positivity) hB_ge
    rwa [Real.log_div hXpos.ne' (by norm_num), hlogX] at this
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloga_pos : 99 ≤ Real.log a := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  -- the ratio
  have hratio : (124 : ℝ) / 100 ≤ Real.log B / Real.log a := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hloglog : (24 : ℝ) / 124 ≤ Real.log (Real.log B) - Real.log (Real.log a) := by
    rw [← Real.log_div hlogB_pos.ne' (by linarith)]
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < Real.log B / Real.log a by positivity)
    have hinv : (Real.log B / Real.log a)⁻¹ ≤ ((124 : ℝ) / 100)⁻¹ := inv_anti₀ (by norm_num) hratio
    have e : ((124 : ℝ) / 100)⁻¹ = 100 / 124 := by norm_num
    linarith only [h1, hinv, e]
  have herr : C / Real.log B + C / Real.log a ≤ 2 / 100 := by
    have h1 : C / Real.log a ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : C / Real.log B ≤ C / Real.log a := by
      apply div_le_div_of_nonneg_left hC (by linarith)
      linarith
    linarith
  have hB1 := (abs_le.1 hmB).1
  have ha1 := (abs_le.1 hma).2
  linarith only [hB1, ha1, hsplit, hloglog, herr]
