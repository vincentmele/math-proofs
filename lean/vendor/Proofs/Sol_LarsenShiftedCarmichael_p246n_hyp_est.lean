/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_hyp_est`, Prove2Me theorem 5df28c61-6e1b-55b9-823f-60490e3c5bbe
  https://prove2.me/theorems/5df28c61-6e1b-55b9-823f-60490e3c5bbe
Submission 4631e247-d748-4b98-b807-026c5d350ab8 by vincentmele,
  submitted 2026-12-30 05:09 UTC, accepted 2026-12-30 05:13 UTC.
Statement by vincentmele, published 2026-12-30 04:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_hyp_est`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246n_hyperbola

/-! Partial sums of `f = (μ ∗ a) ∗ h` by Dirichlet's hyperbola method, from an ideal-count type estimate for the
partial sums of `a` and de la Vallée-Poussin type bounds for `Σ μ(d)` and `Σ μ(d)/d`. -/

namespace LarsenShiftedCarmichael.P246nHE

open Finset

/-- `Σ_{d ≤ K} d^{β - 1} ≤ K^β / β` for `0 < β ≤ 1` (Bernoulli's inequality, telescoping). -/
private lemma he_pow_sum (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) ^ (β - 1) ≤ (K : ℝ) ^ β / β := by
  induction K with
  | zero => simp [Real.zero_rpow hβ0.ne']
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ht : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    have ht0 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by linarith
    have hK : (K : ℝ) = ((K + 1 : ℕ) : ℝ) * (1 + (-1 / ((K + 1 : ℕ) : ℝ))) := by
      push_cast
      field_simp
      ring
    have hu : (0 : ℝ) ≤ 1 + (-1 / ((K + 1 : ℕ) : ℝ)) := by
      have : 1 / ((K + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one ht0).mpr ht
      rw [neg_div]
      linarith
    have hbern : (1 + (-1 / ((K + 1 : ℕ) : ℝ))) ^ β ≤ 1 + β * (-1 / ((K + 1 : ℕ) : ℝ)) := by
      apply rpow_one_add_le_one_add_mul_self _ hβ0.le hβ1
      rw [neg_div, neg_le_neg_iff]
      exact (div_le_one ht0).mpr ht
    have h1 : (K : ℝ) ^ β ≤ ((K + 1 : ℕ) : ℝ) ^ β - β * (((K + 1 : ℕ) : ℝ) ^ β / ((K + 1 : ℕ) : ℝ)) := by
      have e : ((K + 1 : ℕ) : ℝ) ^ β * (1 + β * (-1 / ((K + 1 : ℕ) : ℝ))) =
          ((K + 1 : ℕ) : ℝ) ^ β - β * (((K + 1 : ℕ) : ℝ) ^ β / ((K + 1 : ℕ) : ℝ)) := by ring
      rw [← e, hK, Real.mul_rpow ht0.le hu]
      exact mul_le_mul_of_nonneg_left hbern (by positivity)
    have h2 : ((K + 1 : ℕ) : ℝ) ^ (β - 1) = ((K + 1 : ℕ) : ℝ) ^ β / ((K + 1 : ℕ) : ℝ) :=
      Real.rpow_sub_one ht0.ne' β
    have h3 : (K : ℝ) ^ β / β ≤ ((K + 1 : ℕ) : ℝ) ^ β / β - ((K + 1 : ℕ) : ℝ) ^ β / ((K + 1 : ℕ) : ℝ) := by
      have e : ((K + 1 : ℕ) : ℝ) ^ β / β - ((K + 1 : ℕ) : ℝ) ^ β / ((K + 1 : ℕ) : ℝ) =
          (((K + 1 : ℕ) : ℝ) ^ β - β * (((K + 1 : ℕ) : ℝ) ^ β / ((K + 1 : ℕ) : ℝ))) / β := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1 hβ0.le
    rw [h2]
    push_cast at ih h3 ⊢
    linarith

private lemma he_floor_pow_sum (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (D : ℝ) (hD : 0 ≤ D) :
    ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, (d : ℝ) ^ (β - 1) ≤ D ^ β / β := by
  refine (he_pow_sum β hβ0 hβ1 _).trans ?_
  apply div_le_div_of_nonneg_right _ hβ0.le
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hD) hβ0.le

/-- `Σ_{n ≤ Y} a n ≤ Y · Σ_{n ≤ Y} a n / n` for `a ≥ 0`. -/
private lemma he_I_le (a : ℕ → ℝ) (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n) (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n ≤ Y * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hnY : (n : ℝ) ≤ Y := le_trans (by exact_mod_cast h2) (Nat.floor_le hY)
  have ha := ha0 n h1
  have e : Y * (a n / n) = (Y / n) * a n := by ring
  have h3 : 1 ≤ Y / n := (one_le_div hn0).mpr hnY
  rw [e]
  nlinarith

private lemma he_exp_mono (c u v : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-c * Real.sqrt v) ≤ Real.exp (-c * Real.sqrt u) := by
  apply Real.exp_le_exp.mpr
  have := Real.sqrt_le_sqrt huv
  nlinarith

/-- `√(log √X) ≥ √(log Q) / 2` for `√Q ≤ X`. -/
private lemma he_sqrt_log (Q X : ℝ) (hQ : 16 ≤ Q) (hX : Real.sqrt Q ≤ X) :
    Real.sqrt (Real.log Q) / 2 ≤ Real.sqrt (Real.log (Real.sqrt X)) := by
  have hQ0 : 0 < Q := by linarith
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ0
  have hX0 : 0 < X := lt_of_lt_of_le hsQ hX
  have h1 : Real.log Q / 4 ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX0.le]
    have := Real.log_le_log hsQ hX
    rw [Real.log_sqrt hQ0.le] at this
    linarith
  have h2 : Real.sqrt (Real.log Q) / 2 = Real.sqrt (Real.log Q / 4) := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2]
  exact Real.sqrt_le_sqrt h1

/-- The first hyperbola term: main term `κ X m(√X)` plus the ideal-count errors. -/
private lemma he_T1 (s : ℕ) (hs : 1 ≤ s) (a : ℕ → ℝ) (κ E A' c' X : ℝ) (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hI : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n - κ * Y| ≤ E * Y ^ (1 - 2 / ((s : ℝ) + 1)))
    (hm : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
      A' * Real.exp (-c' * Real.sqrt (Real.log y)))
    (hX : 4 ≤ X) :
    |∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m| ≤
      κ * X * (A' * Real.exp (-c' * Real.sqrt (Real.log (Real.sqrt X)))) +
        ((s : ℝ) + 1) / 2 * E * X ^ (1 - 1 / ((s : ℝ) + 1)) := by
  have hX0 : 0 < X := by linarith
  have hD2 : 2 ≤ Real.sqrt X := (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
  have hDX : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hsplit : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m =
      κ * X * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d +
        ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          (∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m - κ * (X / d)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ κ * X)]
    exact mul_le_mul_of_nonneg_left (hm _ hD2) (by positivity)
  · have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hβ0 : (0 : ℝ) < 2 / ((s : ℝ) + 1) := by positivity
    have hβ1 : 2 / ((s : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hs1]
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
        |((ArithmeticFunction.moebius d : ℤ) : ℝ) * (∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m - κ * (X / d))| ≤
          E * X ^ (1 - 2 / ((s : ℝ) + 1)) * (d : ℝ) ^ (2 / ((s : ℝ) + 1) - 1) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdX : (d : ℝ) ≤ X := le_trans (le_trans (by exact_mod_cast hd2) (Nat.floor_le (by positivity))) hDX
      have hXd : 1 ≤ X / d := (one_le_div hd0).mpr hdX
      rw [abs_mul]
      have hμ : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := d)
        exact_mod_cast this
      have h1 := hI (X / d) hXd
      have h2 : (X / d) ^ (1 - 2 / ((s : ℝ) + 1)) =
          X ^ (1 - 2 / ((s : ℝ) + 1)) * (d : ℝ) ^ (2 / ((s : ℝ) + 1) - 1) := by
        rw [Real.div_rpow hX0.le hd0.le, div_eq_mul_inv, ← Real.rpow_neg hd0.le]
        congr 2
        ring
      rw [h2] at h1
      calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m - κ * (X / d)|
          ≤ 1 * |∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m - κ * (X / d)| :=
            mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
        _ ≤ E * X ^ (1 - 2 / ((s : ℝ) + 1)) * (d : ℝ) ^ (2 / ((s : ℝ) + 1) - 1) := by
            rw [one_mul, mul_assoc]; exact h1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum := he_floor_pow_sum (2 / ((s : ℝ) + 1)) hβ0 hβ1 (Real.sqrt X) (Real.sqrt_nonneg X)
    have hE' : 0 ≤ E * X ^ (1 - 2 / ((s : ℝ) + 1)) := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hE').trans (le_of_eq ?_)
    have hD : Real.sqrt X ^ (2 / ((s : ℝ) + 1)) = X ^ (1 / ((s : ℝ) + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
      congr 1
      field_simp
    rw [hD]
    have hXX : X ^ (1 - 2 / ((s : ℝ) + 1)) * X ^ (1 / ((s : ℝ) + 1)) = X ^ (1 - 1 / ((s : ℝ) + 1)) := by
      rw [← Real.rpow_add hX0]
      congr 1
      field_simp
      ring
    rw [div_div_eq_mul_div]
    calc E * X ^ (1 - 2 / ((s : ℝ) + 1)) * (X ^ (1 / ((s : ℝ) + 1)) * ((s : ℝ) + 1) / 2) =
        ((s : ℝ) + 1) / 2 * E * (X ^ (1 - 2 / ((s : ℝ) + 1)) * X ^ (1 / ((s : ℝ) + 1))) := by ring
      _ = ((s : ℝ) + 1) / 2 * E * X ^ (1 - 1 / ((s : ℝ) + 1)) := by rw [hXX]

/-- The second and third hyperbola terms. -/
private lemma he_T23 (s : ℕ) (a : ℕ → ℝ) (A c X Q : ℝ) (hA : 0 < A) (hc : 0 < c)
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y)))
    (hX : 4 ≤ X) (hXQ : X ≤ Q) :
    |∑ m ∈ Finset.Icc 1 ⌊X / Real.sqrt X⌋₊, a m *
        ∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| +
      |(∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ⌊X / Real.sqrt X⌋₊, a m| ≤
      2 * A * X * (1 + Real.log Q) ^ s * Real.exp (-c * Real.sqrt (Real.log (Real.sqrt X))) := by
  have hX0 : 0 < X := by linarith
  have hD2 : 2 ≤ Real.sqrt X := (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
  have hD0 : 0 < Real.sqrt X := by linarith
  have hXD : X / Real.sqrt X = Real.sqrt X := Real.div_sqrt
  have hlogD : 0 ≤ Real.log (Real.sqrt X) := Real.log_nonneg (by linarith)
  set e := Real.exp (-c * Real.sqrt (Real.log (Real.sqrt X))) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hlogQ : (1 + Real.log (Real.sqrt X)) ^ s ≤ (1 + Real.log Q) ^ s := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.log_le_log hD0 (le_trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))) hXQ)
    linarith
  have hS1 : ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a n / n ≤ (1 + Real.log Q) ^ s :=
    (ha1 _ (by linarith)).trans hlogQ
  rw [hXD]
  -- the second term
  have hT2 : |∑ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a m *
        ∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * X * (1 + Real.log Q) ^ s * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
        |a m * ∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
          A * X * e * (a m / m) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hmD : (m : ℝ) ≤ Real.sqrt X := le_trans (by exact_mod_cast hm2) (Nat.floor_le hD0.le)
      have hXm : Real.sqrt X ≤ X / m := by
        rw [le_div_iff₀ hm0]
        calc Real.sqrt X * m ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left hmD hD0.le
          _ = X := Real.mul_self_sqrt hX0.le
      have h1 := hM (X / m) (le_trans hD2 hXm)
      have h2 : Real.exp (-c * Real.sqrt (Real.log (X / m))) ≤ e :=
        he_exp_mono c _ _ hc hlogD (Real.log_le_log hD0 hXm)
      rw [abs_mul, abs_of_nonneg (ha0 m hm1)]
      calc a m * |∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)|
          ≤ a m * (A * (X / m) * e) := by
            apply mul_le_mul_of_nonneg_left _ (ha0 m hm1)
            refine h1.trans ?_
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = A * X * e * (a m / m) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    calc A * X * e * ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a m / m ≤ A * X * e * (1 + Real.log Q) ^ s :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = A * X * (1 + Real.log Q) ^ s * e := by ring
  -- the third term
  have hT3 : |(∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a m| ≤ A * X * (1 + Real.log Q) ^ s * e := by
    have hI0 : 0 ≤ ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a m :=
      Finset.sum_nonneg fun m hm => ha0 m (Finset.mem_Icc.mp hm).1
    have hI1 : ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a m ≤ Real.sqrt X * (1 + Real.log Q) ^ s :=
      (he_I_le a ha0 _ hD0.le).trans (mul_le_mul_of_nonneg_left hS1 hD0.le)
    rw [abs_mul, abs_of_nonneg hI0]
    calc |∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
          ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, a m
        ≤ (A * Real.sqrt X * e) * (Real.sqrt X * (1 + Real.log Q) ^ s) :=
          mul_le_mul (hM _ hD2) hI1 hI0 (by positivity)
      _ = A * (Real.sqrt X * Real.sqrt X) * (1 + Real.log Q) ^ s * e := by ring
      _ = A * X * (1 + Real.log Q) ^ s * e := by rw [Real.mul_self_sqrt hX0.le]
  linarith

private lemma he_abs3 (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
  have h1 := abs_add_le x y
  have h2 := abs_add_le (x + y) (-z)
  rw [abs_neg, ← sub_eq_add_neg] at h2
  linarith

/-- The partial sum `B(X) = Σ_{n ≤ X} (μ ∗ a)(n)` for `√Q ≤ X ≤ Q`. -/
private lemma he_BX (s : ℕ) (hs : 1 ≤ s) (a b : ℕ → ℝ) (κ E A A' c c' X Q : ℝ)
    (hκ : 0 ≤ κ) (hE : 0 ≤ E) (hA : 0 < A) (hA' : 0 < A') (hc : 0 < c) (hc' : 0 < c')
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s)
    (hb : ∀ n, 1 ≤ n → b n = ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2)
    (hI : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n - κ * Y| ≤ E * Y ^ (1 - 2 / ((s : ℝ) + 1)))
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y)))
    (hm : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
      A' * Real.exp (-c' * Real.sqrt (Real.log y)))
    (hQ : 16 ≤ Q) (hX : Real.sqrt Q ≤ X) (hXQ : X ≤ Q) :
    |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n| ≤
      X * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
        ((s : ℝ) + 1) / 2 * E * X ^ (1 - 1 / ((s : ℝ) + 1)) := by
  have hsQ : 4 ≤ Real.sqrt Q := (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
  have hX4 : 4 ≤ X := le_trans hsQ hX
  have hX0 : 0 < X := by linarith
  have hD1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hDX : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hB : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal,
        (fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) x.1 * a x.2 :=
    Finset.sum_congr rfl fun n hn => hb n (Finset.mem_Icc.mp hn).1
  rw [hB, LarsenShiftedCarmichael.p246n_hyperbola (fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) a X
    (Real.sqrt X) hD1 hDX]
  have h1 := he_T1 s hs a κ E A' c' X hκ hE hI hm hX4
  have h23 := he_T23 s a A c X Q hA hc ha0 ha1 hM hX4 hXQ
  have hsl := he_sqrt_log Q X hQ hX
  have hlq : 0 ≤ Real.sqrt (Real.log Q) := Real.sqrt_nonneg _
  have hmin1 : min c c' ≤ c := min_le_left _ _
  have hmin2 : min c c' ≤ c' := min_le_right _ _
  have hmin0 : 0 < min c c' := lt_min hc hc'
  have he1 : Real.exp (-c' * Real.sqrt (Real.log (Real.sqrt X))) ≤
      Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have he2 : Real.exp (-c * Real.sqrt (Real.log (Real.sqrt X))) ≤
      Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  refine (he_abs3 _ _ _).trans ?_
  beta_reduce
  have hpow : 0 ≤ (1 + Real.log Q) ^ s := by
    have : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
    positivity
  have k1 : κ * X * (A' * Real.exp (-c' * Real.sqrt (Real.log (Real.sqrt X)))) ≤
      κ * X * (A' * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 hA'.le) (by positivity)
  have k2 : 2 * A * X * (1 + Real.log Q) ^ s * Real.exp (-c * Real.sqrt (Real.log (Real.sqrt X))) ≤
      2 * A * X * (1 + Real.log Q) ^ s * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) :=
    mul_le_mul_of_nonneg_left he2 (by positivity)
  have e : X * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) =
      κ * X * (A' * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
        2 * A * X * (1 + Real.log Q) ^ s * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) := by ring
  rw [e]
  linarith

/-- `Σ_{q ≤ N} (b ∗ h)(q) = Σ_{e ≤ N} h(e) Σ_{d ≤ N/e} b(d)`. -/
private lemma he_swap (b h f : ℕ → ℝ) (hf : ∀ q, 1 ≤ q → f q = ∑ x ∈ q.divisorsAntidiagonal, b x.1 * h x.2) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 N, f q = ∑ e ∈ Finset.Icc 1 N, h e * ∑ d ∈ Finset.Icc 1 (N / e), b d := by
  have hIcc : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := fun K => by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  let b' : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else b n, by simp⟩
  let h' : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else h n, by simp⟩
  have hb' : ∀ n, n ≠ 0 → b' n = b n := fun n hn => by
    show (if n = 0 then 0 else b n) = b n
    rw [if_neg hn]
  have hh' : ∀ n, n ≠ 0 → h' n = h n := fun n hn => by
    show (if n = 0 then 0 else h n) = h n
    rw [if_neg hn]
  have key := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum h' b' N
  rw [mul_comm h' b'] at key
  simp only [hIcc]
  have h1 : ∑ q ∈ Finset.Ioc 0 N, f q = ∑ q ∈ Finset.Ioc 0 N, (b' * h') q := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : 1 ≤ q := (Finset.mem_Ioc.mp hq).1
    rw [hf q hq0, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hx'
      exact hx'.2 hx'.1.symm
    have hx2 : x.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hx'
      exact hx'.2 hx'.1.symm
    rw [hb' _ hx1, hh' _ hx2]
  rw [h1, key]
  apply Finset.sum_congr rfl
  intro e he
  rw [hh' _ (Finset.mem_Ioc.mp he).1.ne']
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [hb' _ (Finset.mem_Ioc.mp hd).1.ne']

private lemma he_div_le (Q e σ : ℝ) (hQ : 0 ≤ Q) (he : 1 ≤ e) (hσ : σ ≤ 1) : Q / e ≤ Q * e ^ (-σ) := by
  have he0 : 0 < e := by linarith
  have h1 : e ^ (-1 : ℝ) ≤ e ^ (-σ) := Real.rpow_le_rpow_of_exponent_le he (by linarith)
  rw [Real.rpow_neg_one] at h1
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h1 hQ

private lemma he_div_rpow (Q e σ : ℝ) (hQ : 0 ≤ Q) (he : 0 < e) : (Q / e) ^ σ = Q ^ σ * e ^ (-σ) := by
  rw [Real.div_rpow hQ he.le, Real.rpow_neg he.le, div_eq_mul_inv]

/-- For `√Q ≤ e`: `Q / e ≤ Q e^{-σ} Q^{-1/(2(s+1))}`, `σ = 1 - 1/(s+1)`. -/
private lemma he_tail_factor (s : ℕ) (Q e : ℝ) (hQ : 16 ≤ Q) (he : Real.sqrt Q ≤ e) :
    Q / e ≤ Q * e ^ (-(1 - 1 / ((s : ℝ) + 1))) * Q ^ (-1 / (2 * ((s : ℝ) + 1))) := by
  have hQ0 : 0 < Q := by linarith
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ0
  have he0 : 0 < e := lt_of_lt_of_le hsQ he
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have h1 : e ^ (-1 : ℝ) = e ^ (-(1 - 1 / ((s : ℝ) + 1))) * e ^ (-1 / ((s : ℝ) + 1)) := by
    rw [← Real.rpow_add he0]
    congr 1
    ring
  have h2 : e ^ (-1 / ((s : ℝ) + 1)) ≤ Real.sqrt Q ^ (-1 / ((s : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos hsQ he (by
      apply div_nonpos_of_nonpos_of_nonneg (by norm_num) hs1.le)
  have h3 : Real.sqrt Q ^ (-1 / ((s : ℝ) + 1)) = Q ^ (-1 / (2 * ((s : ℝ) + 1))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ0.le]
    congr 1
    field_simp
  rw [Real.rpow_neg_one] at h1
  rw [div_eq_mul_inv, h1, ← h3, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ0.le
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg he0.le _)

end LarsenShiftedCarmichael.P246nHE

open LarsenShiftedCarmichael.P246nHE in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_hyp_est (s : ℕ) (hs : 1 ≤ s) (a b h f : ℕ → ℝ) (κ E H A A' c c' : ℝ)
    (hκ : 0 ≤ κ) (hE : 0 ≤ E) (hA : 0 < A) (hA' : 0 < A') (hc : 0 < c) (hc' : 0 < c')
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s)
    (hb : ∀ n, 1 ≤ n → b n = ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2)
    (hb1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, |b n| ≤ Y * (1 + Real.log Y) ^ s)
    (hf : ∀ q, 1 ≤ q → f q = ∑ x ∈ q.divisorsAntidiagonal, b x.1 * h x.2)
    (hI : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n - κ * Y| ≤ E * Y ^ (1 - 2 / ((s : ℝ) + 1)))
    (hh : ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤ H)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y)))
    (hm : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
      A' * Real.exp (-c' * Real.sqrt (Real.log y)))
    (Q : ℝ) (hQ : 16 ≤ Q) :
    |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, f q| ≤
      H * Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) +
        ((s : ℝ) + 3) * E * Q ^ (-1 / ((s : ℝ) + 1)) + (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
  have hQ0 : 0 < Q := by linarith
  have hsQ4 : 4 ≤ Real.sqrt Q := (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
  have hsQ0 : 0 < Real.sqrt Q := by linarith
  have hsQQ : Real.sqrt Q ≤ Q := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hRN : ⌊Real.sqrt Q⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hsQQ
  have hH0 : 0 ≤ H := by
    have := hh 0
    simpa using this
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ (1 + Real.log Q) ^ s := by positivity
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hσ1 : 1 - 1 / ((s : ℝ) + 1) ≤ 1 := by
    have : 0 ≤ 1 / ((s : ℝ) + 1) := by positivity
    linarith
  have hK₁ : 0 ≤ (κ * A' + 2 * A * (1 + Real.log Q) ^ s) *
      Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) := by positivity
  have hIcc : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := fun K => by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he_swap b h f hf ⌊Q⌋₊]
  simp only [← Nat.floor_div_natCast]
  rw [hIcc ⌊Q⌋₊, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hRN]
  refine (abs_add_le _ _).trans ?_
  -- the range e ≤ √Q
  have hmain : |∑ e ∈ Finset.Ioc 0 ⌊Real.sqrt Q⌋₊, h e * ∑ d ∈ Finset.Icc 1 ⌊Q / e⌋₊, b d| ≤
      H * (Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) *
        Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
        ((s : ℝ) + 1) / 2 * E * Q ^ (1 - 1 / ((s : ℝ) + 1))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ e ∈ Finset.Ioc 0 ⌊Real.sqrt Q⌋₊, |h e * ∑ d ∈ Finset.Icc 1 ⌊Q / e⌋₊, b d| ≤
        |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) *
          (Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) *
            Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
            ((s : ℝ) + 1) / 2 * E * Q ^ (1 - 1 / ((s : ℝ) + 1))) := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_Ioc.mp he
      have he1' : (1 : ℝ) ≤ e := by exact_mod_cast he1
      have he0 : (0 : ℝ) < e := by linarith
      have heQ : (e : ℝ) ≤ Real.sqrt Q := le_trans (by exact_mod_cast he2) (Nat.floor_le hsQ0.le)
      have hX1 : Real.sqrt Q ≤ Q / e := by
        rw [le_div_iff₀ he0]
        calc Real.sqrt Q * e ≤ Real.sqrt Q * Real.sqrt Q := mul_le_mul_of_nonneg_left heQ hsQ0.le
          _ = Q := Real.mul_self_sqrt hQ0.le
      have hX2 : Q / e ≤ Q := div_le_self hQ0.le he1'
      have hB := he_BX s hs a b κ E A A' c c' (Q / e) Q hκ hE hA hA' hc hc' ha0 ha1 hb hI hM hm hQ hX1 hX2
      have hd1 := he_div_le Q e (1 - 1 / ((s : ℝ) + 1)) hQ0.le he1' hσ1
      have hd2 := he_div_rpow Q e (1 - 1 / ((s : ℝ) + 1)) hQ0.le he0
      have hep : 0 ≤ (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) := Real.rpow_nonneg he0.le _
      rw [abs_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine hB.trans ?_
      rw [hd2]
      have e1 : (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) *
          (Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
            ((s : ℝ) + 1) / 2 * E * Q ^ (1 - 1 / ((s : ℝ) + 1))) =
          Q * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) *
            ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
            ((s : ℝ) + 1) / 2 * E * (Q ^ (1 - 1 / ((s : ℝ) + 1)) * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))) := by
        ring
      rw [e1]
      exact add_le_add (mul_le_mul_of_nonneg_right hd1 hK₁) le_rfl
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hhR := hh ⌊Real.sqrt Q⌋₊
    rw [hIcc] at hhR
    exact mul_le_mul_of_nonneg_right hhR (by positivity)
  -- the range e > √Q
  have htail : |∑ e ∈ Finset.Ioc ⌊Real.sqrt Q⌋₊ ⌊Q⌋₊, h e * ∑ d ∈ Finset.Icc 1 ⌊Q / e⌋₊, b d| ≤
      H * (Q * (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ e ∈ Finset.Ioc ⌊Real.sqrt Q⌋₊ ⌊Q⌋₊, |h e * ∑ d ∈ Finset.Icc 1 ⌊Q / e⌋₊, b d| ≤
        |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) *
          (Q * (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_Ioc.mp he
      have heQ : Real.sqrt Q ≤ e := by
        have h1 := Nat.lt_floor_add_one (Real.sqrt Q)
        have h2 : ((⌊Real.sqrt Q⌋₊ : ℕ) : ℝ) + 1 ≤ e := by exact_mod_cast he1
        linarith
      have he0 : (0 : ℝ) < e := lt_of_lt_of_le hsQ0 heQ
      have heN : (e : ℝ) ≤ Q := le_trans (by exact_mod_cast he2) (Nat.floor_le hQ0.le)
      have hQe : 1 ≤ Q / e := (one_le_div he0).mpr heN
      have hB : |∑ d ∈ Finset.Icc 1 ⌊Q / e⌋₊, b d| ≤ Q / e * (1 + Real.log Q) ^ s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((hb1 _ hQe).trans ?_)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hQe])
        have := Real.log_le_log (by positivity) (div_le_self hQ0.le (by linarith : (1 : ℝ) ≤ e))
        linarith
      have htf := he_tail_factor s Q e hQ heQ
      rw [abs_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine hB.trans ?_
      calc Q / e * (1 + Real.log Q) ^ s ≤
          Q * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) * Q ^ (-1 / (2 * ((s : ℝ) + 1))) * (1 + Real.log Q) ^ s :=
            mul_le_mul_of_nonneg_right htf hP0
        _ = (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) * (Q * (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsub : ∑ e ∈ Finset.Ioc ⌊Real.sqrt Q⌋₊ ⌊Q⌋₊, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤
        ∑ e ∈ Finset.Ioc 0 ⌊Q⌋₊, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        rw [Finset.mem_Ioc] at he ⊢
        omega
      · intro e _ _
        exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hhN := hh ⌊Q⌋₊
    rw [hIcc] at hhN
    exact mul_le_mul_of_nonneg_right (hsub.trans hhN) (by positivity)
  -- combine
  have hQs : Q ^ (1 - 1 / ((s : ℝ) + 1)) = Q * Q ^ (-1 / ((s : ℝ) + 1)) := by
    rw [show 1 - 1 / ((s : ℝ) + 1) = 1 + -1 / ((s : ℝ) + 1) by ring, Real.rpow_add hQ0, Real.rpow_one]
  rw [hQs] at hmain
  have hc2 : ((s : ℝ) + 1) / 2 ≤ (s : ℝ) + 3 := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have hEQ : 0 ≤ E * Q ^ (-1 / ((s : ℝ) + 1)) := mul_nonneg hE (Real.rpow_nonneg hQ0.le _)
  have hfin : H * (Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) *
        Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q))) +
        ((s : ℝ) + 1) / 2 * E * (Q * Q ^ (-1 / ((s : ℝ) + 1)))) +
      H * (Q * (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) =
      H * Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) +
        ((s : ℝ) + 1) / 2 * (E * Q ^ (-1 / ((s : ℝ) + 1))) +
        (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by ring
  have hHQ : 0 ≤ H * Q := mul_nonneg hH0 hQ0.le
  calc _ ≤ _ := add_le_add hmain htail
    _ = _ := hfin
    _ ≤ H * Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) +
        ((s : ℝ) + 3) * E * Q ^ (-1 / ((s : ℝ) + 1)) + (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
      apply mul_le_mul_of_nonneg_left _ hHQ
      have := mul_le_mul_of_nonneg_right hc2 hEQ
      rw [mul_assoc ((s : ℝ) + 3)]
      linarith
