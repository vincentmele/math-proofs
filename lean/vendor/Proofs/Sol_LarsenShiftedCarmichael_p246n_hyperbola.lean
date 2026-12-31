/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_hyperbola`, Prove2Me theorem a75ed7a0-ac96-5453-821c-3c38a154f18e
  https://prove2.me/theorems/a75ed7a0-ac96-5453-821c-3c38a154f18e
Submission e1207982-518b-4cf1-ab88-0d4b1c174795 by vincentmele,
  submitted 2026-12-30 05:08 UTC, accepted 2026-12-30 05:09 UTC.
Statement by vincentmele, published 2026-12-30 04:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_hyperbola`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Dirichlet's hyperbola identity for `Σ_{de ≤ X} g(d) a(e)`, split at `d ≤ D` or `e ≤ X/D`. -/

namespace LarsenShiftedCarmichael.P246nHY

open Finset

private lemma hy_Icc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- `Σ_{n ≤ N} Σ_{de = n} g(d) a(e) = Σ_{d ≤ N} g(d) Σ_{m ≤ N/d} a(m)`. -/
private lemma hy_conv (g a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * a x.2 =
      ∑ d ∈ Finset.Ioc 0 N, g d * ∑ m ∈ Finset.Ioc 0 (N / d), a m := by
  let g' : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else g n, by simp⟩
  let a' : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  have hg' : ∀ n, n ≠ 0 → g' n = g n := fun n hn => by
    show (if n = 0 then 0 else g n) = g n
    rw [if_neg hn]
  have ha' : ∀ n, n ≠ 0 → a' n = a n := fun n hn => by
    show (if n = 0 then 0 else a n) = a n
    rw [if_neg hn]
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum g' a' N
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (g' * a') n =
      ∑ n ∈ Finset.Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * a x.2 := by
    apply Finset.sum_congr rfl
    intro n _
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hx'
      exact hx'.2 hx'.1.symm
    have h2 : x.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hx'
      exact hx'.2 hx'.1.symm
    rw [hg' _ h1, ha' _ h2]
  have h2 : ∑ n ∈ Finset.Ioc 0 N, g' n * ∑ m ∈ Finset.Ioc 0 (N / n), a' m =
      ∑ d ∈ Finset.Ioc 0 N, g d * ∑ m ∈ Finset.Ioc 0 (N / d), a m := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hg' _ (Finset.mem_Ioc.mp hn).1.ne']
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    rw [ha' _ (Finset.mem_Ioc.mp hm).1.ne']
  rw [← h1, h, h2]

/-- The swap of the part `d > U` of the double sum. -/
private lemma hy_swap (g a : ℕ → ℝ) (X D : ℝ) (hD : 1 ≤ D) (hDX : D ≤ X) :
    ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊X⌋₊, g d * ∑ m ∈ Finset.Ioc 0 (⌊X⌋₊ / d), a m =
      ∑ m ∈ Finset.Ioc 0 ⌊X / D⌋₊, a m * ∑ d ∈ Finset.Ioc ⌊D⌋₊ (⌊X⌋₊ / m), g d := by
  have hX0 : 0 ≤ X := by linarith
  have hD0 : 0 < D := by linarith
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.Ioc 0 ⌊X / D⌋₊) (s' := fun m => Finset.Ioc ⌊D⌋₊ (⌊X⌋₊ / m))]
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro d _
    ring
  · intro d m
    simp only [Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hUd, hdN⟩, hm0, hmN⟩
      have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hUd
      have hmd : m * d ≤ ⌊X⌋₊ := (Nat.le_div_iff_mul_le hd0).mp hmN
      refine ⟨⟨hUd, (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hmd)⟩, hm0, ?_⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hD0]
      have h1 : D < d := by
        have := Nat.lt_floor_add_one D
        have h2 : ((⌊D⌋₊ : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hUd
        linarith
      have h3 : ((m * d : ℕ) : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hmd
      have h4 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0
      push_cast at h3
      have hm' : (0 : ℝ) ≤ m := by positivity
      nlinarith
    · rintro ⟨⟨hUd, hdN⟩, hm0, hmV⟩
      have hdm : d * m ≤ ⌊X⌋₊ := (Nat.le_div_iff_mul_le hm0).mp hdN
      have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hUd
      refine ⟨⟨hUd, le_trans hdN (Nat.div_le_self _ _)⟩, hm0, ?_⟩
      exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hdm)

/-- For `m ≤ X/D` one has `⌊D⌋₊ ≤ ⌊X⌋₊ / m`. -/
private lemma hy_le (X D : ℝ) (hD : 1 ≤ D) (hDX : D ≤ X) (m : ℕ) (hm : m ∈ Finset.Ioc 0 ⌊X / D⌋₊) :
    ⌊D⌋₊ ≤ ⌊X⌋₊ / m := by
  have hD0 : 0 < D := by linarith
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨hm0, hmV⟩ := Finset.mem_Ioc.mp hm
  have h1 : (m : ℝ) ≤ X / D := le_trans (by exact_mod_cast hmV) (Nat.floor_le (div_nonneg hX0 hD0.le))
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2 : D ≤ X / m := by
    rw [le_div_iff₀ hm0']
    rw [le_div_iff₀ hD0] at h1
    linarith
  rw [← Nat.floor_div_natCast]
  exact Nat.floor_le_floor h2

end LarsenShiftedCarmichael.P246nHY

open LarsenShiftedCarmichael.P246nHY in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_hyperbola (g a : ℕ → ℝ) (X D : ℝ) (hD : 1 ≤ D) (hDX : D ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * a x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, g d * ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m +
        ∑ m ∈ Finset.Icc 1 ⌊X / D⌋₊, a m * ∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, g d -
        (∑ d ∈ Finset.Icc 1 ⌊D⌋₊, g d) * ∑ m ∈ Finset.Icc 1 ⌊X / D⌋₊, a m := by
  simp only [hy_Icc, Nat.floor_div_natCast]
  rw [hy_conv]
  have hUN : ⌊D⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor hDX
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hUN, hy_swap g a X D hD hDX]
  have h4 : ∀ m ∈ Finset.Ioc 0 ⌊X / D⌋₊, a m * ∑ d ∈ Finset.Ioc ⌊D⌋₊ (⌊X⌋₊ / m), g d =
      a m * ∑ d ∈ Finset.Ioc 0 (⌊X⌋₊ / m), g d - a m * ∑ d ∈ Finset.Ioc 0 ⌊D⌋₊, g d := by
    intro m hm
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (hy_le X D hD hDX m hm)]
    ring
  rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, Finset.mul_sum]
  have h5 : ∑ m ∈ Finset.Ioc 0 ⌊X / D⌋₊, a m * ∑ d ∈ Finset.Ioc 0 ⌊D⌋₊, g d =
      ∑ i ∈ Finset.Ioc 0 ⌊X / D⌋₊, (∑ d ∈ Finset.Ioc 0 ⌊D⌋₊, g d) * a i := by
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h5]
  ring
