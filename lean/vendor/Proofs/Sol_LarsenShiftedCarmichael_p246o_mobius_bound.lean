/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246o_mobius_bound`, Prove2Me theorem 342ddd0b-b518-5440-8498-b36702ca2e05
  https://prove2.me/theorems/342ddd0b-b518-5440-8498-b36702ca2e05
Submission 0e3718e9-f602-4d4c-a492-da731433d236 by vincentmele,
  submitted 2026-12-30 04:55 UTC, accepted 2026-12-30 04:56 UTC.
Statement by vincentmele, published 2026-12-30 03:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_mobius_bound`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246o_riesz_bound

/-!
# The Mertens function with the de la Vallée Poussin error term

From the Riesz mean `S(x) = ∑_{n ≤ x} μ(n)(x - n)` (`p246o_riesz_bound`:
`|S(x)| ≤ B x² exp(-b√log x)`) to `M(x) = ∑_{n ≤ x} μ(n)`: for `h ≥ 0`,
`S(x + h) - S(x) = h M(x) + ∑_{x < n ≤ x+h} μ(n)(x + h - n)`, and the last sum is at most `h(h + 1)`.
Take `h = x exp(-(b/2)√log x)`.
-/

open Finset

namespace P246oMobius

/-- The Riesz mean `∑_{n ≤ x} μ(n) (x - n)`. -/
private noncomputable def S (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n)

/-- The Mertens function. -/
private noncomputable def M (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

private lemma abs_mu_le (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- Unsmoothing: `h |M(x)| ≤ |S(x+h)| + |S(x)| + h(h+1)`. -/
private lemma unsmooth {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * |M x| ≤ |S (x + h)| + |S x| + h * (h + 1) := by
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hunion : Icc 1 ⌊x + h⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 ⌊x⌋₊) (Ioc ⌊x⌋₊ ⌊x + h⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  obtain ⟨R, hR⟩ : ∃ R : ℝ, (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)) = R := ⟨_, rfl⟩
  have hS : S (x + h) = S x + h * M x + R := by
    unfold S M
    rw [hunion, sum_union hdisj, hR]
    have : ∀ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n) =
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n) + h * ((ArithmeticFunction.moebius n : ℤ) : ℝ) :=
      fun n _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum]
  have hRle : |R| ≤ h * (h + 1) := by
    rw [← hR]
    have hterm : ∀ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊,
        |((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)| ≤ h := by
      intro n hn
      rw [mem_Ioc] at hn
      have h1 : x < (n : ℝ) := Nat.lt_of_floor_lt hn.1
      have h2 : (n : ℝ) ≤ x + h :=
        le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + h - n)]
      calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * (x + h - n) ≤ 1 * (x + h - n) :=
            mul_le_mul_of_nonneg_right (abs_mu_le n) (by linarith)
        _ ≤ h := by linarith
    have hcard : ((Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
      rw [Nat.card_Ioc, Nat.cast_sub hfl]
      have e1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
      have e2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    calc |∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)|
        ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, |((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x + h - n)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, h := sum_le_sum hterm
      _ = ((Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * h := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (h + 1) * h := mul_le_mul_of_nonneg_right hcard hh
      _ = h * (h + 1) := by ring
  have heq : h * M x = S (x + h) - S x - R := by rw [hS]; ring
  calc h * |M x| = |h * M x| := by rw [abs_mul, abs_of_nonneg hh]
    _ = |S (x + h) - S x - R| := by rw [heq]
    _ ≤ |S (x + h)| + |S x| + |R| := by
        have := abs_sub (S (x + h) - S x) R
        have := abs_sub (S (x + h)) (S x)
        linarith
    _ ≤ |S (x + h)| + |S x| + h * (h + 1) := by linarith

end P246oMobius

open P246oMobius in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_mobius_bound :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ y : ℝ, 2 ≤ y →
        |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
          A * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
  obtain ⟨B, b, hB, hb, hSb⟩ := LarsenShiftedCarmichael.p246o_riesz_bound
  refine ⟨5 * B + 1 + Real.exp (b ^ 2 / 16), b / 2, by positivity, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, Real.sqrt (Real.log x) = u := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [← hu]; exact Real.sqrt_nonneg _
  have hL : Real.log x = u ^ 2 := by rw [← hu, Real.sq_sqrt hlog0]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, Real.exp (-(b / 2) * u) = E := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [← hE]; exact Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [← hE, Real.exp_le_one_iff]
    have : 0 ≤ b / 2 * u := mul_nonneg (by positivity) hu0
    linarith
  have hEE : Real.exp (-b * u) = E * E := by
    rw [← hE, ← Real.exp_add]; congr 1; ring
  set h : ℝ := x * E with hh
  have hh0 : 0 < h := mul_pos hx0 hE0
  have hhx : h ≤ x := by
    have := mul_le_mul_of_nonneg_left hE1 hx0.le; rw [mul_one] at this; exact this
  -- the two Riesz means
  have hS1 : |S (x + h)| ≤ 4 * B * x ^ 2 * (E * E) := by
    have h1 := hSb (x + h) (by linarith)
    have hmono : Real.exp (-b * Real.sqrt (Real.log (x + h))) ≤ Real.exp (-b * u) := by
      apply Real.exp_le_exp.mpr
      have : u ≤ Real.sqrt (Real.log (x + h)) := by
        rw [← hu]; exact Real.sqrt_le_sqrt (Real.log_le_log hx0 (by linarith))
      have := mul_le_mul_of_nonneg_left this hb.le
      linarith
    have hsq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    calc |S (x + h)| ≤ B * (x + h) ^ 2 * Real.exp (-b * Real.sqrt (Real.log (x + h))) := h1
      _ ≤ B * (4 * x ^ 2) * Real.exp (-b * u) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsq hB.le) hmono (Real.exp_pos _).le
          positivity
      _ = 4 * B * x ^ 2 * (E * E) := by rw [hEE]; ring
  have hS2 : |S x| ≤ B * x ^ 2 * (E * E) := by
    have h1 := hSb x hx
    rw [hu, hEE] at h1
    exact h1
  -- unsmoothing
  have hU := unsmooth hx0.le hh0.le
  have hkey : |M x| ≤ 5 * B * x * E + x * E + 1 := by
    have h2 : h * |M x| ≤ h * (5 * B * x * E + x * E + 1) := by
      have e : h * (5 * B * x * E + x * E + 1) = 5 * B * x ^ 2 * (E * E) + h * (h + 1) := by
        rw [hh]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left h2 hh0
  -- `1 ≤ exp(b²/16) x E`
  have hone : 1 ≤ Real.exp (b ^ 2 / 16) * (x * E) := by
    have hx' : x = Real.exp (u ^ 2) := by rw [← hL, Real.exp_log hx0]
    rw [hx', ← hE, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith [sq_nonneg (u - b / 4)]
  have hgoal : |M x| ≤ (5 * B + 1 + Real.exp (b ^ 2 / 16)) * x * E := by
    have e : (5 * B + 1 + Real.exp (b ^ 2 / 16)) * x * E =
        5 * B * x * E + x * E + Real.exp (b ^ 2 / 16) * (x * E) := by ring
    rw [e]; linarith
  show |M x| ≤ (5 * B + 1 + Real.exp (b ^ 2 / 16)) * x * Real.exp (-(b / 2) * Real.sqrt (Real.log x))
  rw [hu, hE]
  exact hgoal
