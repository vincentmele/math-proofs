/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_lc_iff`, Prove2Me theorem 02e89bda-47ae-50ba-b478-d7dd5c05707d
  https://prove2.me/theorems/02e89bda-47ae-50ba-b478-d7dd5c05707d
Submission 3c5f633f-7034-482c-a891-8afdd7c6c541 by vincentmele,
  submitted 2026-12-30 19:54 UTC, accepted 2026-12-30 20:04 UTC.
Statement by vincentmele, published 2026-12-30 19:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 20:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_iff`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_lc_necessity
import Theorems.Thm_LarsenShiftedCarmichael_thm_lc_compat

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_iff (m : ℕ) (hm : 0 < m) (r : ℤ) :
    (∃ n : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m]) ↔ IsLCCompatible r m := by
  refine ⟨fun ⟨n, hn, hnr⟩ => lc_necessity m hm r n hn hnr, fun hr => ?_⟩
  obtain ⟨x₀, hx₀⟩ := thm_lc_compat m hm r hr (1 / 216) (by norm_num)
  set x : ℝ := max x₀ 2 with hx
  have h1 := hx₀ x (le_max_left _ _)
  have h2 : (1 : ℝ) < x ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.one_lt_rpow (by have := le_max_right x₀ 2; linarith) (by norm_num)
  have h3 : (0 : ℝ) < (lcCountAP r m x : ℝ) := by linarith
  have h4 : lcCountAP r m x ≠ 0 := by
    intro h; rw [h] at h3; simp at h3
  have h5 : {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧
      (n : ℝ) ≤ x}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact h4 (by unfold lcCountAP; rw [h]; simp)
  obtain ⟨n, hn1, hn2, -⟩ := h5
  exact ⟨n, hn1, hn2⟩
