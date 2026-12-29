/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244d_cheb`, Prove2Me theorem babf4935-1e96-5884-9090-f9a0f33c2c25
  https://prove2.me/theorems/babf4935-1e96-5884-9090-f9a0f33c2c25
Submission 466831ff-ac86-48c8-a4fb-faf25656de8f by vincentmele,
  submitted 2026-12-27 01:11 UTC, accepted 2026-12-27 01:14 UTC.
Statement by vincentmele, published 2026-12-27 00:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244d_cheb`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Filter in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244d_cheb : ∃ Cπ : ℝ, 1 ≤ Cπ ∧
    ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  set T' : ℝ := max T 2 with hT'
  have hT2 : 2 ≤ T' := le_max_right _ _
  refine ⟨max (max (Real.log 4 + 1) (2 * Real.log T')) 1, le_max_right _ _, fun t ht => ?_⟩
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlog]
  by_cases hbig : T' ≤ t
  · have h := hT t (le_trans (le_max_left _ _) hbig)
    rw [le_div_iff₀ hlog] at h
    have hc : Real.log 4 + 1 ≤ max (max (Real.log 4 + 1) (2 * Real.log T')) 1 :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    nlinarith
  · rw [not_le] at hbig
    have h1 : Nat.primeCounting ⌊t⌋₊ ≤ ⌊t⌋₊ + 1 := Nat.count_le Nat.Prime
    have h2 : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ 2 * t := by
      have : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      linarith
    have h4 : Real.log t ≤ Real.log T' := Real.log_le_log (by linarith) hbig.le
    have hc : 2 * Real.log T' ≤ max (max (Real.log 4 + 1) (2 * Real.log T')) 1 :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    nlinarith
