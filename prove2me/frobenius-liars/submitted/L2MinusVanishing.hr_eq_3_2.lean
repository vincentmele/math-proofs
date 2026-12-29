import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245d_hr_finite
import Theorems.Thm_L2MinusVanishing_p245d_hr_asymptotic

open L2MinusVanishing

/-- The integer form. -/
lemma hr_int (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log a + 1 := by
  classical
  by_cases hb : b < 128
  · have := p245d_hr_finite a b ha hab hb
    linarith
  · push Not at hb
    by_cases ha' : 128 ≤ a
    · have := p245d_hr_asymptotic a b ha' hab
      linarith
    · push Not at ha'
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => p < 128)]
      have h1 : ((Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p)).filter (fun p => p < 128) =
          (Finset.Icc 1 127).filter (fun p : ℕ => p.Prime ∧ a ≤ p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨h1, by omega⟩, h3, h4⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, by omega⟩, h3, h4⟩, by omega⟩
      have h2 : ((Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p)).filter (fun p => ¬ p < 128) =
          (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ 128 ≤ p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨h1, h2⟩, h3, by omega⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3, by omega⟩, by omega⟩
      rw [h1, h2]
      have e1 := p245d_hr_finite a 127 ha (by omega) (by norm_num)
      have e2 := p245d_hr_asymptotic 128 b (le_refl _) hb
      have e3 : Real.log ((127 : ℕ) : ℝ) ≤ Real.log ((128 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      simp only [Nat.cast_ofNat] at e1 e2 e3
      linarith

theorem solution (w z : ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)), Real.log p / (p : ℝ) ≤
      Real.log (z / w) + 1 := by
  classical
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlogzw : Real.log (z / w) = Real.log z - Real.log w := Real.log_div hz0.ne' hw0.ne'
  have hnn : 0 ≤ Real.log z - Real.log w :=
    sub_nonneg.2 (Real.log_le_log hw0 hwz)
  have hset : (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)) =
      (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ ⌈w⌉₊ ≤ p) := by
    apply Finset.filter_congr
    intro p _
    rw [Nat.ceil_le]
  rw [hset, hlogzw]
  have ha : 2 ≤ ⌈w⌉₊ := by
    have : 1 < ⌈w⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
    omega
  by_cases hlt : ⌊z⌋₊ < ⌈w⌉₊
  · have : ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ ⌈w⌉₊ ≤ p),
        Real.log p / (p : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have := Finset.mem_filter.1 hp
      have := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
      omega
    rw [this]; linarith
  · push Not at hlt
    have h := hr_int ⌈w⌉₊ ⌊z⌋₊ ha hlt
    have hb1 : 1 ≤ ⌊z⌋₊ := le_trans (by omega) hlt
    have hb0 : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
    have h1 : Real.log ⌊z⌋₊ ≤ Real.log z := Real.log_le_log hb0 (Nat.floor_le hz0.le)
    have h2 : Real.log w ≤ Real.log ⌈w⌉₊ := Real.log_le_log hw0 (Nat.le_ceil w)
    linarith
