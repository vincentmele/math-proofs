import Mathlib

theorem solution (k : ℕ) :
    (2 : ℝ) ^ k / ((k : ℝ) + 1) ≤ (k.choose (k / 2) : ℝ) := by
  have hsum : ∑ i ∈ Finset.range (k + 1), k.choose i = 2 ^ k := Nat.sum_range_choose k
  have hle : ∑ i ∈ Finset.range (k + 1), k.choose i ≤ (k + 1) * k.choose (k / 2) := by
    calc ∑ i ∈ Finset.range (k + 1), k.choose i
        ≤ ∑ _i ∈ Finset.range (k + 1), k.choose (k / 2) :=
          Finset.sum_le_sum fun i _ => Nat.choose_le_middle i k
      _ = (k + 1) * k.choose (k / 2) := by simp
  have h : 2 ^ k ≤ (k + 1) * k.choose (k / 2) := hsum ▸ hle
  have h' : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (k.choose (k / 2) : ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  linarith
