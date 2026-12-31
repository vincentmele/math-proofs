import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_lc_necessity
import Theorems.Thm_LarsenShiftedCarmichael_thm_lc_compat

open LarsenShiftedCarmichael in
theorem solution (m : ℕ) (hm : 0 < m) (r : ℤ) :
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
