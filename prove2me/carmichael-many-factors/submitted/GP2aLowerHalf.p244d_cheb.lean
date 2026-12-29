import Mathlib

open Filter in
theorem solution : ∃ Cπ : ℝ, 1 ≤ Cπ ∧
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
