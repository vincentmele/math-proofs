/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_landau`, Prove2Me theorem 7e1a23cd-7b6c-5301-8f45-3391a7fa0706
  https://prove2.me/theorems/7e1a23cd-7b6c-5301-8f45-3391a7fa0706
Submission 8c404698-44ea-41d6-afc3-17166e30ce29 by vincentmele,
  submitted 2026-12-30 06:10 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 05:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_landau`;
  17 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_kernel
import Theorems.Thm_LarsenShiftedCarmichael_p246i_upper
import Theorems.Thm_LarsenShiftedCarmichael_p246i_abel

/-!
# Landau's estimate for the `n`-th difference of the smoothed ideal count

From `p246i_kernel`: `Ω(y) = κ y^{n+1}/(n+1)! + Z₀ y^n/n! + ∑_{m ≥ 1} τ_m m^{-n-1} F(m y)` with
`|F(w)| ≤ A D^{1+1/2n} w^{n-1/2-1/2n}`, `|Ξ_z F(w)| ≤ A z^n D^{1/2n} w^{1/2-1/2n}` (`0 < z ≤ w`), `|Z₀| ≤ √D κ`,
`A = (n+1)^{16(n+1)}`. Apply `Ξ_z` (step `z = D^{1/(n+1)} x^{(n-1)/(n+1)}`) at `x`:
* `Ξ_z(y^{n+1}/(n+1)!)(x) = z^n (x + n z/2)` and `Ξ_z(y^n/n!)(x) = z^n` (iterated integrals);
* `Ξ_z ∑_m τ_m m^{-n-1} F(m y) = ∑_m τ_m m^{-n-1} (Ξ_{mz} F)(m x)`; for `m ≤ z` the second kernel bound, for `m > z`
  the first, and the τ-sums by `p246i_abel` with the linear bound of `p246i_upper`;
* `D^{1/2n} (xz)^{1/2-1/2n} = z` and `D^{1+1/2n} x^n (xz)^{-1/2-1/2n} = z^{n+1}`.
-/

open NumberField fwdDiff Set

namespace P246iLandau

/-- `Q_k(t) = t^k / k!`. -/
private noncomputable def Q (k : ℕ) (t : ℝ) : ℝ := t ^ k / (k.factorial : ℝ)

private lemma Q_cont (k : ℕ) : Continuous (Q k) := (continuous_pow k).div_const _

private lemma integral_pow_div (k : ℕ) (a b : ℝ) :
    ∫ t in a..b, t ^ k / (k.factorial : ℝ) =
      b ^ (k + 1) / ((k + 1).factorial : ℝ) - a ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma Q_step (k : ℕ) (v z : ℝ) : Q (k + 1) (v + z) - Q (k + 1) v = ∫ t in (0 : ℝ)..z, Q k (v + t) := by
  rw [intervalIntegral.integral_comp_add_left (Q k) v, add_zero]
  unfold Q
  exact (integral_pow_div k v (v + z)).symm

/-- The `k`-th difference commutes with `v ↦ ∫_0^z f(v + t) dt`. -/
private lemma iter_integral (z : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ) (u : ℝ) :
    ((fwdDiff z)^[k] (fun v => ∫ t in (0 : ℝ)..z, f (v + t))) u =
      ∫ t in (0 : ℝ)..z, ((fwdDiff z)^[k] f) (u + t) := by
  simp_rw [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact congrArg f (by ring)
  · intro l _
    exact (continuous_const.mul (hf.comp ((continuous_const.add continuous_id).add
      continuous_const))).intervalIntegrable _ _

private lemma iter_Q_self (z : ℝ) (k : ℕ) (u : ℝ) : ((fwdDiff z)^[k] (Q k)) u = z ^ k := by
  induction k generalizing u with
  | zero => simp [Q]
  | succ k ih =>
    have hstep : fwdDiff z (Q (k + 1)) = fun v => ∫ t in (0 : ℝ)..z, Q k (v + t) := by
      funext v; exact Q_step k v z
    rw [Function.iterate_succ_apply, hstep, iter_integral z (Q k) (Q_cont k) k u]
    simp only [ih]
    simp [pow_succ]
    ring

private lemma iter_Q_succ (z : ℝ) (k : ℕ) (u : ℝ) :
    ((fwdDiff z)^[k] (Q (k + 1))) u = z ^ k * (u + (k : ℝ) * z / 2) := by
  induction k generalizing u with
  | zero => simp [Q]
  | succ k ih =>
    have hstep : fwdDiff z (Q (k + 1 + 1)) = fun v => ∫ t in (0 : ℝ)..z, Q (k + 1) (v + t) := by
      funext v; exact Q_step (k + 1) v z
    rw [Function.iterate_succ_apply, hstep, iter_integral z (Q (k + 1)) (Q_cont _) k u]
    simp only [ih]
    rw [intervalIntegral.integral_const_mul]
    have h : ∫ t in (0 : ℝ)..z, (u + t + (k : ℝ) * z / 2) = z * (u + (k : ℝ) * z / 2) + z ^ 2 / 2 := by
      have e : (fun t : ℝ => u + t + (k : ℝ) * z / 2) = fun t => t + (u + (k : ℝ) * z / 2) := by
        funext t; ring
      rw [e]
      have h' := intervalIntegral.integral_comp_add_right (fun s : ℝ => s) (u + (k : ℝ) * z / 2)
        (a := 0) (b := z)
      rw [h', integral_id]
      ring
    rw [h]; push_cast; ring

/-- The `k`-th difference as an explicit sum. -/
private lemma iter_eq_sum (z : ℝ) (f : ℝ → ℝ) (k : ℕ) (u : ℝ) :
    ((fwdDiff z)^[k] f) u =
      ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * f (u + (l : ℝ) * z) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- `w^{n+1} = D x^{n-1}` for `w = D^{1/(n+1)} x^{(n-1)/(n+1)}`. -/
private lemma w_pow (D x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 ≤ D) (hx : 0 ≤ x) :
    (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ (n + 1) = D * x ^ (n - 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_pow, ← Real.rpow_natCast (D ^ _), ← Real.rpow_mul hD, ← Real.rpow_natCast (x ^ _),
    ← Real.rpow_mul hx]
  have h1 : 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  have h2 : ((n : ℝ) - 1) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; field_simp
  rw [h1, h2, Real.rpow_one, Real.rpow_natCast]

/-- `log z = (log D + (n-1) log x)/(n+1)`. -/
private lemma log_w (D x : ℝ) (n : ℕ) (hD : 0 < D) (hx : 0 < x) :
    Real.log (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) =
      (Real.log D + ((n : ℝ) - 1) * Real.log x) / ((n : ℝ) + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hD, Real.log_rpow hx]
  field_simp

/-- `D^{1/2n} x^{1/2-1/2n} z^{1/2-1/2n} = z`. -/
private lemma ident1 (D x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 < D) (hx : 0 < x) :
    D ^ (1 / (2 * (n : ℝ))) * x ^ (1 / 2 - 1 / (2 * (n : ℝ))) *
        (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ (1 / 2 - 1 / (2 * (n : ℝ))) =
      D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hz)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hD, Real.log_rpow hx, Real.log_rpow hz, log_w D x n hD hx]
  have h2n : (2 : ℝ) * n ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `D^{1+1/2n} x^{n-1/2-1/2n} z^{-1/2-1/2n} = z^{n+1}`. -/
private lemma ident2 (D x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 < D) (hx : 0 < x) :
    D ^ (1 + 1 / (2 * (n : ℝ))) * x ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))) *
        (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ (-(1 / 2) - 1 / (2 * (n : ℝ))) =
      (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by positivity
  apply (Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hD, Real.log_rpow hx, Real.log_rpow hz, Real.log_pow, log_w D x n hD hx]
  have h2n : (2 : ℝ) * n ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `16 · 2^n (n+1)^n ≤ (n+1)^{4(n+1)}`. -/
private lemma const_aux (n : ℕ) (hn : 2 ≤ n) :
    (16 : ℝ) * 2 ^ n * ((n : ℝ) + 1) ^ n ≤ ((n : ℝ) + 1) ^ (4 * ((n : ℝ) + 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h4 : ((n : ℝ) + 1) ^ (4 * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (4 * (n + 1)) := by
    rw [← Real.rpow_natCast]; congr 1; norm_cast
  rw [h4]
  have h16 : (16 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h2 : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
  calc (16 : ℝ) * 2 ^ n * ((n : ℝ) + 1) ^ n ≤ ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ n := by
        gcongr
    _ = ((n : ℝ) + 1) ^ (2 * n + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ ((n : ℝ) + 1) ^ (4 * (n + 1)) := pow_le_pow_right₀ hb (by omega)


private lemma sum_range_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, f (m + 1) = ∑ m ∈ Finset.Icc 1 N, f m := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- `(1+q)`-algebra for the head term. -/
private lemma head_alg (t q A z E x ν : ℝ) (n : ℕ) (hq : 0 < q) (hx : 0 ≤ x) :
    t / q ^ (n + 1) * (A * (q * z) ^ n * E * (q * x) ^ ν) = A * z ^ n * E * x ^ ν * (t * q ^ (ν - 1)) := by
  rw [mul_pow, Real.mul_rpow hq.le hx, Real.rpow_sub_one hq.ne' ν, pow_succ]
  have : 0 < q ^ n := by positivity
  field_simp

/-- `(1+q)`-algebra for the tail term. -/
private lemma tail_alg (t q A E Y e : ℝ) (n : ℕ) (hq : 0 < q) (hY : 0 ≤ Y) :
    t / q ^ (n + 1) * (2 ^ n * (A * E * (q * Y) ^ e)) = 2 ^ n * A * E * Y ^ e * (t * q ^ (e - ((n + 1 : ℕ) : ℝ))) := by
  rw [Real.mul_rpow hq.le hY, Real.rpow_sub hq e ((n + 1 : ℕ) : ℝ), Real.rpow_natCast]
  have : 0 < q ^ (n + 1) := by positivity
  field_simp

set_option maxHeartbeats 4000000 in
/-- The remainder after the `n`-th difference. -/
private lemma rem_bound (n : ℕ) (hn2 : 2 ≤ n) (τ : ℕ → ℝ) (hτ0 : ∀ m, 0 ≤ τ m) (F : ℝ → ℝ)
    (A D B x z : ℝ) (hA0 : 0 ≤ A) (hD0 : 0 < D) (hB0 : 0 ≤ B) (hx0 : 0 < x) (hz0 : 0 < z)
    (hzx : z ≤ x) (hz1 : 1 ≤ z)
    (hz : z = D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)))
    (h3 : ∀ w : ℝ, 0 < w →
      |F w| ≤ A * D ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))))
    (h4 : ∀ w z : ℝ, 0 < z → z ≤ w →
        |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * F (w + (l : ℝ) * z)| ≤
          A * z ^ n * D ^ (1 / (2 * (n : ℝ))) * w ^ (1 / 2 - 1 / (2 * (n : ℝ))))
    (hhead : ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, τ m * (m : ℝ) ^ (-(1 / 2 + 1 / (2 * (n : ℝ)))) ≤
        B / (1 - (1 / 2 + 1 / (2 * (n : ℝ)))) * z ^ (1 - (1 / 2 + 1 / (2 * (n : ℝ)))))
    (hsumT : Summable (fun m : ℕ => τ (m + 1) * ((m : ℝ) + 1) ^ (-(3 / 2 + 1 / (2 * (n : ℝ))))))
    (htail : ∑' m : ℕ, (if z < (m : ℝ) + 1 then τ (m + 1) * ((m : ℝ) + 1) ^ (-(3 / 2 + 1 / (2 * (n : ℝ))))
        else 0) ≤ B * 1 * 2 ^ (3 / 2 + 1 / (2 * (n : ℝ))) * (1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1)) *
          z ^ (1 - (3 / 2 + 1 / (2 * (n : ℝ))))) :
    |∑' m : ℕ, τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) *
        ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z))| ≤
      A * B * (16 * 2 ^ n * ((n : ℝ) + 1) ^ n) * z ^ (n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hinv : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv4 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set ν : ℝ := 1 / 2 - 1 / (2 * (n : ℝ)) with hνdef
  set e : ℝ := (n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)) with hedef
  have he0 : 0 ≤ e := by rw [hedef]; linarith
  have hen : e ≤ n := by rw [hedef]; linarith
  set Ch : ℝ := A * z ^ n * D ^ (1 / (2 * (n : ℝ))) * x ^ ν with hChdef
  have hCh0 : 0 ≤ Ch := by positivity
  set Ct : ℝ := 2 ^ n * A * D ^ (1 + 1 / (2 * (n : ℝ))) * (((n : ℝ) + 1) * x) ^ e with hCtdef
  have hCt0 : 0 ≤ Ct := by positivity
  set hd : ℕ → ℝ := fun m => if ((m : ℝ) + 1) ≤ z then
      Ch * (τ (m + 1) * ((m : ℝ) + 1) ^ (-(1 / 2 + 1 / (2 * (n : ℝ))))) else 0 with hhddef
  set tl : ℕ → ℝ := fun m => Ct * (if z < (m : ℝ) + 1 then
      τ (m + 1) * ((m : ℝ) + 1) ^ (-(3 / 2 + 1 / (2 * (n : ℝ)))) else 0) with htldef
  set g : ℕ → ℝ := fun m => τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) *
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
        F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z)) with hgdef
  have hgle : ∀ m, |g m| ≤ hd m + tl m := by
    intro m
    have hq : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hτq : 0 ≤ τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) := by have := hτ0 (m + 1); positivity
    have hgm : |g m| = τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) *
        |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z))| := by
      rw [hgdef]; simp only; rw [abs_mul, abs_of_nonneg hτq]
    by_cases hmz : (m : ℝ) + 1 ≤ z
    · have htl0 : tl m = 0 := by
        simp only [htldef]; rw [if_neg (not_lt.mpr hmz), mul_zero]
      rw [htl0, add_zero, hgm]
      simp only [hhddef]
      rw [if_pos hmz]
      have hb := h4 (((m : ℝ) + 1) * x) (((m : ℝ) + 1) * z) (by positivity)
        (mul_le_mul_of_nonneg_left hzx hq.le)
      calc τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) *
              (n.choose l : ℝ) * F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z))|
          ≤ τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * (A * (((m : ℝ) + 1) * z) ^ n * D ^ (1 / (2 * (n : ℝ))) *
              (((m : ℝ) + 1) * x) ^ ν) := mul_le_mul_of_nonneg_left hb hτq
        _ = Ch * (τ (m + 1) * ((m : ℝ) + 1) ^ (ν - 1)) := head_alg _ _ _ _ _ _ _ n hq hx0.le
        _ = Ch * (τ (m + 1) * ((m : ℝ) + 1) ^ (-(1 / 2 + 1 / (2 * (n : ℝ))))) := by
            congr 3; rw [hνdef]; ring
    · push Not at hmz
      have hhd0 : hd m = 0 := by
        simp only [hhddef]; rw [if_neg (not_le.mpr hmz)]
      rw [hhd0, zero_add, hgm]
      simp only [htldef]
      rw [if_pos hmz]
      have hFb : ∀ l ∈ Finset.range (n + 1), |(-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z))| ≤ (n.choose l : ℝ) *
            (A * D ^ (1 + 1 / (2 * (n : ℝ))) * (((m : ℝ) + 1) * (((n : ℝ) + 1) * x)) ^ e) := by
        intro l hl
        have hln : (l : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hpos : 0 < ((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z) := by positivity
        refine le_trans (h3 _ hpos) ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow hpos.le _ he0
        have : (l : ℝ) * z ≤ (n : ℝ) * x := mul_le_mul hln hzx hz0.le (by positivity)
        nlinarith
      have hsum2 : ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      calc τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) *
              (n.choose l : ℝ) * F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z))|
          ≤ τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) *
              (A * D ^ (1 + 1 / (2 * (n : ℝ))) * (((m : ℝ) + 1) * (((n : ℝ) + 1) * x)) ^ e) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hFb)) hτq
        _ = τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * (2 ^ n * (A * D ^ (1 + 1 / (2 * (n : ℝ))) *
              (((m : ℝ) + 1) * (((n : ℝ) + 1) * x)) ^ e)) := by rw [← Finset.sum_mul, hsum2]
        _ = Ct * (τ (m + 1) * ((m : ℝ) + 1) ^ (e - ((n + 1 : ℕ) : ℝ))) :=
            tail_alg _ _ _ _ _ _ n hq (by positivity)
        _ = Ct * (τ (m + 1) * ((m : ℝ) + 1) ^ (-(3 / 2 + 1 / (2 * (n : ℝ))))) := by
            congr 3; rw [hedef]; push_cast; ring
  -- summability
  have hsumHd : Summable hd := by
    refine summable_of_ne_finset_zero (s := Finset.range ⌊z⌋₊) fun m hm => ?_
    simp only [hhddef]
    rw [if_neg]
    intro h
    apply hm
    rw [Finset.mem_range]
    have : m + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; exact h)
    omega
  have hind : Summable (fun m : ℕ => if z < (m : ℝ) + 1 then
      τ (m + 1) * ((m : ℝ) + 1) ^ (-(3 / 2 + 1 / (2 * (n : ℝ)))) else 0) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hsumT
    · split_ifs
      · have := hτ0 (m + 1); positivity
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · have := hτ0 (m + 1); positivity
  have hsumTl : Summable tl := hind.mul_left Ct
  have hsumg : Summable (fun m => |g m|) :=
    Summable.of_nonneg_of_le (fun m => abs_nonneg _) hgle (hsumHd.add hsumTl)
  -- the head sum
  have hHd : ∑' m, hd m = Ch * ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, τ m * (m : ℝ) ^ (-(1 / 2 + 1 / (2 * (n : ℝ)))) := by
    rw [tsum_eq_sum (s := Finset.range ⌊z⌋₊)]
    · rw [← sum_range_shift (fun m => τ m * (m : ℝ) ^ (-(1 / 2 + 1 / (2 * (n : ℝ))))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hhddef]
      rw [if_pos]
      · push_cast; ring
      · have : m + 1 ≤ ⌊z⌋₊ := Finset.mem_range.mp hm
        have h' : ((m + 1 : ℕ) : ℝ) ≤ z := (Nat.le_floor_iff hz0.le).mp this
        push_cast at h'; exact h'
    · intro m hm
      simp only [hhddef]
      rw [if_neg]
      intro h; apply hm; rw [Finset.mem_range]
      have : m + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; exact h)
      omega
  have hTl : ∑' m, tl m ≤ Ct * (B * 1 * 2 ^ (3 / 2 + 1 / (2 * (n : ℝ))) *
      (1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1)) * z ^ (1 - (3 / 2 + 1 / (2 * (n : ℝ))))) := by
    simp only [htldef]; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left htail hCt0
  -- the identities
  have hid1 := ident1 D x n hn1 hD0 hx0
  have hid2 := ident2 D x n hn1 hD0 hx0
  rw [← hz] at hid1 hid2
  have hnu4 : 1 / ν ≤ 4 := by
    rw [hνdef, div_le_iff₀ (by linarith)]; linarith
  have hHdb : ∑' m, hd m ≤ A * B * 4 * z ^ (n + 1) := by
    rw [hHd]
    have h1θ : 1 - (1 / 2 + 1 / (2 * (n : ℝ))) = ν := by rw [hνdef]; ring
    rw [h1θ] at hhead
    calc Ch * ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, τ m * (m : ℝ) ^ (-(1 / 2 + 1 / (2 * (n : ℝ))))
        ≤ Ch * (B / ν * z ^ ν) := mul_le_mul_of_nonneg_left hhead hCh0
      _ = A * B * (1 / ν) * (z ^ n * (D ^ (1 / (2 * (n : ℝ))) * x ^ ν * z ^ ν)) := by
          rw [hChdef]; ring
      _ = A * B * (1 / ν) * z ^ (n + 1) := by rw [hid1, pow_succ]
      _ ≤ A * B * 4 * z ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnu4 (by positivity)
  have hTlb : ∑' m, tl m ≤ A * B * (12 * 2 ^ n * ((n : ℝ) + 1) ^ n) * z ^ (n + 1) := by
    refine hTl.trans ?_
    have h1θ : 1 - (3 / 2 + 1 / (2 * (n : ℝ))) = -(1 / 2) - 1 / (2 * (n : ℝ)) := by ring
    rw [h1θ]
    have hb1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hpe : ((n : ℝ) + 1) ^ e ≤ ((n : ℝ) + 1) ^ n := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hb1 hen
    have h2θ : (2 : ℝ) ^ (3 / 2 + 1 / (2 * (n : ℝ))) ≤ 4 := by
      calc (2 : ℝ) ^ (3 / 2 + 1 / (2 * (n : ℝ))) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have h3θ : 1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1) ≤ 3 := by
      have : (1 : ℝ) / 2 ≤ 3 / 2 + 1 / (2 * (n : ℝ)) - 1 := by linarith
      have : 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hfac : Ct * (B * 1 * 2 ^ (3 / 2 + 1 / (2 * (n : ℝ))) * (1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1)) *
        z ^ (-(1 / 2) - 1 / (2 * (n : ℝ)))) =
        A * B * 2 ^ n * ((n : ℝ) + 1) ^ e * 2 ^ (3 / 2 + 1 / (2 * (n : ℝ))) *
          (1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1)) *
          (D ^ (1 + 1 / (2 * (n : ℝ))) * x ^ e * z ^ (-(1 / 2) - 1 / (2 * (n : ℝ)))) := by
      rw [hCtdef, Real.mul_rpow (by positivity) hx0.le]; ring
    rw [hfac, hedef] at *
    rw [hid2]
    have hAB : 0 ≤ A * B * 2 ^ n := by positivity
    have h3θ0 : 0 ≤ 1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1) := by
      have : 0 < 3 / 2 + 1 / (2 * (n : ℝ)) - 1 := by linarith
      positivity
    calc A * B * 2 ^ n * ((n : ℝ) + 1) ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))) *
          2 ^ (3 / 2 + 1 / (2 * (n : ℝ))) * (1 + 1 / (3 / 2 + 1 / (2 * (n : ℝ)) - 1)) * z ^ (n + 1)
        ≤ A * B * 2 ^ n * ((n : ℝ) + 1) ^ n * 4 * 3 * z ^ (n + 1) := by gcongr
      _ = A * B * (12 * 2 ^ n * ((n : ℝ) + 1) ^ n) * z ^ (n + 1) := by ring
  -- conclude
  calc |∑' m, g m| ≤ ∑' m, |g m| := by
        have := norm_tsum_le_tsum_norm (f := g) (by simpa [Real.norm_eq_abs] using hsumg)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' m, (hd m + tl m) := Summable.tsum_le_tsum hgle hsumg (hsumHd.add hsumTl)
    _ = ∑' m, hd m + ∑' m, tl m := Summable.tsum_add hsumHd hsumTl
    _ ≤ A * B * 4 * z ^ (n + 1) + A * B * (12 * 2 ^ n * ((n : ℝ) + 1) ^ n) * z ^ (n + 1) := add_le_add hHdb hTlb
    _ ≤ A * B * (16 * 2 ^ n * ((n : ℝ) + 1) ^ n) * z ^ (n + 1) := by
        have h1 : (1 : ℝ) ≤ 2 ^ n * ((n : ℝ) + 1) ^ n := one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
        have : 0 ≤ A * B * z ^ (n + 1) := by positivity
        nlinarith

end P246iLandau

set_option maxHeartbeats 4000000 in
open P246iLandau in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_landau (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (x z : ℝ) (hx : 2 * Real.sqrt |(discr K : ℝ)| ≤ x)
    (hz : z = |(discr K : ℝ)| ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) :
    |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) -
        dedekindZeta_residue K * x * z ^ n| ≤
      ((n : ℝ) * dedekindZeta_residue K +
          ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ n) * z ^ (n + 1) := by
  obtain ⟨Z₀, F, h1, h3, h4, h5⟩ := LarsenShiftedCarmichael.p246i_kernel K n hn hn2
  have hNup := (LarsenShiftedCarmichael.p246i_upper K n hn hn2).2
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  -- the discriminant
  have hdisc : (2 : ℤ) < |discr K| := NumberField.abs_discr_gt_two (by omega)
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (3 : ℤ) ≤ |discr K| := by omega
    rw [← Int.cast_abs]; exact_mod_cast this
  set D : ℝ := |(discr K : ℝ)| with hDdef
  have hD0 : 0 < D := by linarith
  set L : ℝ := Real.log D with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hD0]
    have := Real.exp_one_lt_d9
    linarith
  set κ : ℝ := dedekindZeta_residue K with hκdef
  have hκ : 0 < κ := dedekindZeta_residue_pos K
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) :=
    ⟨_, rfl⟩
  have hτe : ∀ m : ℕ, ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℕ) : ℝ) = τ m :=
    fun m => by rw [hτ]
  simp only [hτe] at h5 hNup ⊢
  have hτ0 : ∀ m, 0 ≤ τ m := fun m => by rw [hτ]; exact Nat.cast_nonneg _
  set A : ℝ := ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * L ^ (n - 1) with hBdef
  have hB0 : 0 ≤ B := by positivity
  -- x, z
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzpow : z ^ (n + 1) = D * x ^ (n - 1) := by rw [hz]; exact w_pow D x n hn1 hD0.le hx0.le
  have hsqz : Real.sqrt D ≤ z := by
    refine (pow_le_pow_iff_left₀ hsqD.le hz0.le (by omega : n + 1 ≠ 0)).mp ?_
    rw [hzpow]
    have hsq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
    have : Real.sqrt D ^ (n + 1) = D * Real.sqrt D ^ (n - 1) := by
      rw [show n + 1 = 2 + (n - 1) by omega, pow_add, hsq2]
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsqD.le (by linarith) _) hD0.le
  have hzx : z ≤ x := by
    refine (pow_le_pow_iff_left₀ hz0.le hx0.le (by omega : n + 1 ≠ 0)).mp ?_
    rw [hzpow, show n + 1 = 2 + (n - 1) by omega, pow_add]
    have hx2 : D ≤ x ^ 2 := by
      have h4 : (2 * Real.sqrt D) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
      have : (2 * Real.sqrt D) ^ 2 = 4 * D := by rw [mul_pow, Real.sq_sqrt hD0.le]; norm_num
      nlinarith
    exact mul_le_mul_of_nonneg_right hx2 (by positivity)
  have hz1 : 1 ≤ z := by
    have : 1 ≤ Real.sqrt D := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  -- exponents
  set ν : ℝ := 1 / 2 - 1 / (2 * (n : ℝ)) with hνdef
  set θ₁ : ℝ := 1 / 2 + 1 / (2 * (n : ℝ)) with hθ₁def
  set θ₂ : ℝ := 3 / 2 + 1 / (2 * (n : ℝ)) with hθ₂def
  have hinv : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv4 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hθ₁0 : 0 < θ₁ := by linarith
  have hθ₁1 : θ₁ < 1 := by linarith
  have hθ₂1 : 1 < θ₂ := by linarith
  -- the abel lemma for τ with the linear bound
  have hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, τ m ≤ B * (k : ℝ) ^ (1 : ℝ) := by
    intro k hk; rw [Real.rpow_one]; exact hNup k hk
  obtain ⟨habH, habT⟩ := LarsenShiftedCarmichael.p246i_abel τ hτ0 B 1 le_rfl hP
  have hhead := habH θ₁ z hθ₁0 hθ₁1 rfl hz1
  obtain ⟨hsumT, htail⟩ := habT θ₂ z hθ₂1 hz1
  -- the main terms
  have hmain : ∀ y : ℝ, 0 < y →
      ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m * (y - (m : ℝ)) ^ n / (n.factorial : ℝ) =
        κ * Q (n + 1) y + Z₀ * Q n y +
          ∑' m : ℕ, τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y) := by
    intro y hy
    rw [(h5 y hy).2]; unfold Q; ring
  have hsumm : ∀ y : ℝ, 0 < y →
      Summable (fun m : ℕ => τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) :=
    fun y hy => (h5 y hy).1
  have hxl : ∀ l : ℕ, 0 < x + (l : ℝ) * z := fun l => by positivity
  -- the remainder after the n-th difference
  set g : ℕ → ℝ := fun m =>
    τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) *
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
        F (((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z)) with hgdef
  have hXi : ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
        ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊, τ m * (x + (l : ℝ) * z - (m : ℝ)) ^ n / (n.factorial : ℝ) =
      κ * (z ^ n * (x + (n : ℝ) * z / 2)) + Z₀ * z ^ n + ∑' m : ℕ, g m := by
    rw [Finset.sum_congr rfl fun l _ => by rw [hmain _ (hxl l), mul_add, mul_add]]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
        (κ * Q (n + 1) (x + (l : ℝ) * z)) = κ * (z ^ n * (x + (n : ℝ) * z / 2)) := by
      rw [← iter_Q_succ z n x, iter_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have e2 : ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
        (Z₀ * Q n (x + (l : ℝ) * z)) = Z₀ * z ^ n := by
      rw [← iter_Q_self z n x, iter_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e1, e2]
    congr 1
    have e3 : ∀ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
        ∑' m : ℕ, τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * (x + (l : ℝ) * z)) =
        ∑' m : ℕ, (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          (τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * (x + (l : ℝ) * z))) :=
      fun l _ => (tsum_mul_left).symm
    rw [Finset.sum_congr rfl e3, ← Summable.tsum_finsetSum (fun l _ => (hsumm _ (hxl l)).mul_left _)]
    refine tsum_congr fun m => ?_
    rw [hgdef]; simp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((m : ℝ) + 1) * (x + (l : ℝ) * z) = ((m : ℝ) + 1) * x + (l : ℝ) * (((m : ℝ) + 1) * z) by ring]
    ring
  have hrem := rem_bound n hn2 τ hτ0 F A D B x z hA0 hD0 hB0 hx0 hz0 hzx hz1 hz h3 h4 hhead hsumT htail
  -- conclude
  rw [hXi]
  have hκz : |Z₀| * z ^ n ≤ κ * z ^ (n + 1) := by
    have : |Z₀| ≤ κ * z := by
      calc |Z₀| ≤ Real.sqrt D * κ := h1
        _ ≤ z * κ := mul_le_mul_of_nonneg_right hsqz hκ.le
        _ = κ * z := mul_comm _ _
    calc |Z₀| * z ^ n ≤ κ * z * z ^ n := mul_le_mul_of_nonneg_right this (by positivity)
      _ = κ * z ^ (n + 1) := by ring
  have hconst : A * B * (16 * 2 ^ n * ((n : ℝ) + 1) ^ n) ≤ ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) * L ^ n := by
    have hca := const_aux n hn2
    have hb1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) =
        ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) *
          ((n : ℝ) + 1) ^ (4 * ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add hb1, ← Real.rpow_add hb1]; congr 1; ring
    have hLn : L ^ (n - 1) ≤ L ^ n := pow_le_pow_right₀ hL1 (by omega)
    rw [e, hAdef, hBdef]
    have h0 : 0 ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) := by positivity
    have hL0 : 0 ≤ L ^ (n - 1) := by positivity
    calc ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * L ^ (n - 1)) *
          (16 * 2 ^ n * ((n : ℝ) + 1) ^ n)
        = ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) *
            (16 * 2 ^ n * ((n : ℝ) + 1) ^ n) * L ^ (n - 1) := by ring
      _ ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) *
            ((n : ℝ) + 1) ^ (4 * ((n : ℝ) + 1)) * L ^ n := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hca h0) hLn hL0 (by positivity)
  have hzn1 : 0 ≤ z ^ (n + 1) := by positivity
  set S := ∑' m : ℕ, g m with hSdef
  have e4 : κ * (z ^ n * (x + (n : ℝ) * z / 2)) + Z₀ * z ^ n + S - κ * x * z ^ n =
      κ * ((n : ℝ) / 2) * z ^ (n + 1) + Z₀ * z ^ n + S := by ring
  rw [e4]
  calc |κ * ((n : ℝ) / 2) * z ^ (n + 1) + Z₀ * z ^ n + S|
      ≤ |κ * ((n : ℝ) / 2) * z ^ (n + 1)| + |Z₀ * z ^ n| + |S| := abs_add_three _ _ _
    _ ≤ κ * ((n : ℝ) / 2) * z ^ (n + 1) + κ * z ^ (n + 1) +
          ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) * L ^ n * z ^ (n + 1) := by
        gcongr
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ z ^ n)]; exact hκz
        · exact hrem.trans (mul_le_mul_of_nonneg_right hconst hzn1)
    _ ≤ ((n : ℝ) * κ + ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) * L ^ n) * z ^ (n + 1) := by
        have : κ * ((n : ℝ) / 2) + κ ≤ (n : ℝ) * κ := by nlinarith
        nlinarith
