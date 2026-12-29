/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_log_lcm`, Prove2Me theorem 29ce5ea8-2c38-5e58-b8dc-e4ecf4410fa2
  https://prove2.me/theorems/29ce5ea8-2c38-5e58-b8dc-e4ecf4410fa2
Submission 5c581414-5835-4700-ae56-7699161aeeae by vincentmele,
  submitted 2026-12-23 04:57 UTC, accepted 2026-12-23 04:57 UTC.
Statement by vincentmele, published 2026-12-23 04:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_log_lcm`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ACarmichael_lcm_smooth_bound
import Theorems.Thm_ACarmichael_primeCounting_le
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_natAbs_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · have h1 : (z : ℝ) = ((z.natAbs : ℤ) : ℝ) := by rw [← h]
    rw [h1, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  · have h1 : (z : ℝ) = -((z.natAbs : ℤ) : ℝ) := by rw [← Int.cast_neg, ← h]
    rw [h1, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem p186_log_lcm (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (α : ℝ) (hα : 0 < α) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α := by
  obtain ⟨Cπ, hCπ, hπ⟩ := ACarmichael.primeCounting_le
  refine ⟨2 * Cπ / α, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((c : ℝ) + |(a : ℝ)| + 2),
    (tendsto_rpow_atTop hα).eventually_ge_atTop 2] with x hx1 hx2 P hP
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hax := abs_nonneg (a : ℝ)
  have hx0 : 1 < x := by linarith
  have hx00 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx0
  set B : ℝ := (c : ℝ) * x + |(a : ℝ)| with hB
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) * 1 ≤ c * x := mul_le_mul hc1 hx0.le (by norm_num) (by linarith)
    linarith
  have hBx2 : B ≤ x ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_left hx1 hx00.le
    have e2 := mul_le_mul_of_nonneg_left hx0.le hax
    first | linarith | nlinarith
  have hlogB : Real.log B ≤ 2 * Real.log x := by
    calc Real.log B ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hBx2
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hbound := ACarmichael.lcm_smooth_bound P (fun p => ((c : ℤ) * p - a).natAbs) (x ^ α) B
    (Real.rpow_nonneg hx00.le _) hB1 (by
      intro s hs
      obtain ⟨hne, hsx, hq⟩ := hP s hs
      refine ⟨Int.natAbs_ne_zero.2 hne, ?_, hq⟩
      have h1 : (((c : ℤ) * s - a).natAbs : ℝ) = |(c : ℝ) * s - a| := by
        rw [p186_natAbs_real]
        first
        | simp
        | (push_cast; rfl)
        | norm_num
      rw [h1]
      have hcs : 0 ≤ (c : ℝ) * s := by positivity
      have hcsx : (c : ℝ) * s ≤ (c : ℝ) * x :=
        mul_le_mul_of_nonneg_left hsx (by positivity)
      have hb1 := le_abs_self (a : ℝ)
      have hb2 := neg_le_abs (a : ℝ)
      rw [hB]
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  have hlogy : Real.log (x ^ α) = α * Real.log x := Real.log_rpow (by linarith) _
  have hπy := hπ (x ^ α) hx2
  rw [hlogy] at hπy
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx00 _
  have hnn : 0 ≤ Cπ * x ^ α / (α * Real.log x) := by positivity
  calc Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ)
      ≤ (Nat.primeCounting ⌊x ^ α⌋₊ : ℝ) * Real.log B := hbound
    _ ≤ (Cπ * x ^ α / (α * Real.log x)) * (2 * Real.log x) :=
        mul_le_mul hπy hlogB hlogB0 hnn
    _ = 2 * Cπ / α * x ^ α := by
        have hαne := hα.ne'
        have hlne := hlx.ne'
        first
        | (field_simp; done)
        | (field_simp; ring)

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_log_lcm (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (α : ℝ) (hα : 0 < α) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α :=
  p186_log_lcm c hc a α hα
