/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_sandwich`, Prove2Me theorem ec4773dd-390e-5c71-a2a7-4e6bb6a6304e
  https://prove2.me/theorems/ec4773dd-390e-5c71-a2a7-4e6bb6a6304e
Submission e7690e98-8d93-4659-8ed0-5a2bf81b848a by vincentmele,
  submitted 2026-12-30 05:46 UTC, accepted 2026-12-30 05:47 UTC.
Statement by vincentmele, published 2026-12-30 05:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_sandwich`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# The `n`-th difference of the Riesz mean of the ideal count (B-splines)

With `P_k(t) = max(t, 0)^k / k!` and `G_k = Δ_z^k P_k` (`k`-th forward difference with step `z`):
* `P_{k+1}(v + z) - P_{k+1}(v) = ∫_0^z P_k(v + t) dt` for `k ≥ 1`, hence `G_{k+1}(u) = ∫_0^z G_k(u + t) dt`;
* by induction from `G_1(u) = max(u + z, 0) - max(u, 0)`: `0 ≤ G_k ≤ z^k`, and `G_k(u) = z^k` for `u ≥ 0`.
The `n`-th difference of `Ω(y) = (1/n!) ∑_{m ≤ y} τ_m (y - m)^n` is `∑_m τ_m G_n(x - m)`, and the ideal count is
`N(y) = ∑_{1 ≤ m ≤ y} τ_m`; the sandwich `z^n N(x) ≤ Ξ_z Ω(x) ≤ z^n N(x + n z)` follows.
-/

open NumberField nonZeroDivisors fwdDiff Set

namespace P246iSandwich

/-- The truncated power `P_k(t) = max(t, 0)^k / k!`. -/
private noncomputable def P (k : ℕ) (t : ℝ) : ℝ := (max t 0) ^ k / (k.factorial : ℝ)

private lemma P_cont (k : ℕ) : Continuous (P k) :=
  ((continuous_id.max continuous_const).pow k).div_const _

private lemma P_nonneg (k : ℕ) (t : ℝ) : 0 ≤ P k t := by
  unfold P; have : 0 ≤ max t 0 := le_max_right t 0; positivity

private lemma P_of_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : P k t = t ^ k / (k.factorial : ℝ) := by
  simp [P, max_eq_left ht]

private lemma P_of_nonpos (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : t ≤ 0) : P k t = 0 := by
  simp [P, max_eq_right ht, zero_pow (by omega : k ≠ 0)]

/-- `∫_a^b t^k/k! dt = (b^{k+1} - a^{k+1})/(k+1)!`. -/
private lemma integral_pow_div (k : ℕ) (a b : ℝ) :
    ∫ t in a..b, t ^ k / (k.factorial : ℝ) =
      b ^ (k + 1) / ((k + 1).factorial : ℝ) - a ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma P_step (k : ℕ) (hk : 1 ≤ k) (v z : ℝ) (hz : 0 ≤ z) :
    P (k + 1) (v + z) - P (k + 1) v = ∫ t in (0 : ℝ)..z, P k (v + t) := by
  rw [intervalIntegral.integral_comp_add_left (P k) v, add_zero]
  rcases le_or_gt 0 v with hv | hv
  · have h : EqOn (P k) (fun t => t ^ k / (k.factorial : ℝ)) (uIcc v (v + z)) := fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      exact P_of_nonneg k (by linarith [ht.1])
    rw [intervalIntegral.integral_congr h, integral_pow_div, P_of_nonneg _ hv, P_of_nonneg _ (by linarith)]
  · rcases le_or_gt (v + z) 0 with hvz | hvz
    · have h : EqOn (P k) (fun _ => (0 : ℝ)) (uIcc v (v + z)) := fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact P_of_nonpos k hk (by linarith [ht.2])
      rw [intervalIntegral.integral_congr h, P_of_nonpos _ (by omega) hvz, P_of_nonpos _ (by omega) hv.le]
      simp
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) ((P_cont k).intervalIntegrable _ _)
        ((P_cont k).intervalIntegrable _ _)]
      have h1 : EqOn (P k) (fun _ => (0 : ℝ)) (uIcc v 0) := fun t ht => by
        rw [uIcc_of_le hv.le] at ht
        exact P_of_nonpos k hk ht.2
      have h2 : EqOn (P k) (fun t => t ^ k / (k.factorial : ℝ)) (uIcc 0 (v + z)) := fun t ht => by
        rw [uIcc_of_le hvz.le] at ht
        exact P_of_nonneg k ht.1
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2, integral_pow_div,
        P_of_nonneg _ hvz.le, P_of_nonpos _ (by omega) hv.le]
      simp

private lemma cont_iter (z : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ) : Continuous ((fwdDiff z)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (continuous_id.add continuous_const)).sub ih

/-- The `k`-th difference commutes with `v ↦ ∫_0^z f(v + t) dt`. -/
private lemma iter_integral (z : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ) (u : ℝ) :
    ((fwdDiff z)^[k] (fun v => ∫ t in (0 : ℝ)..z, f (v + t))) u = ∫ t in (0 : ℝ)..z, ((fwdDiff z)^[k] f) (u + t) := by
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

/-- The B-spline bounds: for `k ≥ 1` and `z > 0`, `0 ≤ G_k ≤ z^k`, and `G_k(u) = z^k` for `u ≥ 0`. -/
private lemma bspline (z : ℝ) (hz : 0 < z) (k : ℕ) (hk : 1 ≤ k) (u : ℝ) :
    0 ≤ ((fwdDiff z)^[k] (P k)) u ∧ ((fwdDiff z)^[k] (P k)) u ≤ z ^ k ∧ (0 ≤ u → ((fwdDiff z)^[k] (P k)) u = z ^ k) := by
  induction k, hk using Nat.le_induction generalizing u with
  | base =>
    simp only [Function.iterate_one, fwdDiff, P, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    refine ⟨?_, ?_, fun hu => ?_⟩
    · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    · rcases le_or_gt 0 u with hu | hu
      · rw [max_eq_left (by linarith), max_eq_left hu]; linarith
      · rw [max_eq_right hu.le, sub_zero]; exact max_le (by linarith) hz.le
    · rw [max_eq_left (by linarith), max_eq_left hu]; ring
  | succ k hk ih =>
    have hstep : fwdDiff z (P (k + 1)) = fun v => ∫ t in (0 : ℝ)..z, P k (v + t) := by
      funext v; exact P_step k hk v z hz.le
    have hG : ((fwdDiff z)^[k + 1] (P (k + 1))) u = ∫ t in (0 : ℝ)..z, ((fwdDiff z)^[k] (P k)) (u + t) := by
      rw [Function.iterate_succ_apply, hstep, iter_integral z (P k) (P_cont k) k u]
    have hint : IntervalIntegrable (fun t => ((fwdDiff z)^[k] (P k)) (u + t)) MeasureTheory.volume 0 z :=
      ((cont_iter z (P k) (P_cont k) k).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [hG]
    refine ⟨?_, ?_, fun hu => ?_⟩
    · exact intervalIntegral.integral_nonneg hz.le fun t _ => (ih (u + t)).1
    · calc ∫ t in (0 : ℝ)..z, ((fwdDiff z)^[k] (P k)) (u + t) ≤ ∫ t in (0 : ℝ)..z, z ^ k :=
            intervalIntegral.integral_mono_on hz.le hint intervalIntegrable_const fun t _ => (ih (u + t)).2.1
        _ = z ^ (k + 1) := by simp [pow_succ]; ring
    · have h : EqOn (fun t => ((fwdDiff z)^[k] (P k)) (u + t)) (fun _ => z ^ k) (uIcc 0 z) := fun t ht => by
        rw [uIcc_of_le hz.le] at ht
        exact (ih (u + t)).2.2 (by linarith [ht.1])
      rw [intervalIntegral.integral_congr h]
      simp [pow_succ]; ring

/-- The `k`-th difference as an explicit sum. -/
private lemma iter_eq_sum (z : ℝ) (k : ℕ) (u : ℝ) :
    ((fwdDiff z)^[k] (P k)) u =
      ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * P k (u + (l : ℝ) * z) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

variable (K : Type) [Field K] [NumberField K]

private lemma card_le_eq_sum (M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M} =
      ∑ m ∈ Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 M = Finset.Ioc 0 M from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (M.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma card_real (y : ℝ) (hy : 0 ≤ y) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ y} : ℝ) =
      ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun I => (Nat.le_floor_iff hy).symm)), card_le_eq_sum]
  push_cast
  rfl

end P246iSandwich

open P246iSandwich in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_sandwich (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn1 : 1 ≤ n) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
    z ^ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x} : ℝ) ≤
        ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) ∧
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) ≤
        z ^ n * (Nat.card {I : (Ideal (𝓞 K))⁰ //
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x + (n : ℝ) * z} : ℝ) := by
  set τ : ℕ → ℝ := fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) with hτ
  have hτ0 : ∀ m, 0 ≤ τ m := fun m => Nat.cast_nonneg _
  set M := ⌊x + (n : ℝ) * z⌋₊ with hM
  -- each inner sum, extended to `m ≤ M` with the truncated power
  have hinner : ∀ l ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊, τ m * (x + (l : ℝ) * z - (m : ℝ)) ^ n / (n.factorial : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, τ m * P n (x - (m : ℝ) + (l : ℝ) * z) := by
    intro l hl
    have hln : (l : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub : Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊ ⊆ Finset.Icc 1 M := by
      apply Finset.Icc_subset_Icc le_rfl
      apply Nat.floor_le_floor
      nlinarith
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : (m : ℝ) ≤ x + (l : ℝ) * z := by
        have := (Finset.mem_Icc.mp hm).2
        exact (Nat.le_floor_iff (by positivity)).mp this
      rw [P_of_nonneg n (by linarith)]
      ring
    · intro m _ hm
      have hlt : ⌊x + (l : ℝ) * z⌋₊ < m := by
        by_contra h; push Not at h
        exact hm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹m ∈ Finset.Icc 1 M›).1, h⟩)
      have : x + (l : ℝ) * z < m := Nat.lt_of_floor_lt hlt
      rw [P_of_nonpos n hn1 (by linarith), mul_zero]
  -- Ξ = ∑_m τ_m G_n(x - m)
  have hXi : ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊, τ m * (x + (l : ℝ) * z - (m : ℝ)) ^ n / (n.factorial : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, τ m * ((fwdDiff z)^[n] (P n)) (x - (m : ℝ)) := by
    rw [Finset.sum_congr rfl fun l hl => by rw [hinner l hl]]
    simp_rw [Finset.mul_sum, iter_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hNx := card_real K x hx
  have hNx' := card_real K (x + (n : ℝ) * z) (by positivity)
  rw [← hM] at hNx'
  change z ^ n * _ ≤ ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊, τ m * (x + (l : ℝ) * z - (m : ℝ)) ^ n / (n.factorial : ℝ) ∧
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊, τ m * (x + (l : ℝ) * z - (m : ℝ)) ^ n / (n.factorial : ℝ) ≤
        z ^ n * _
  rw [hXi, hNx, hNx']
  have hxM : ⌊x⌋₊ ≤ M := Nat.floor_le_floor (by nlinarith)
  constructor
  · -- lower bound
    rw [Finset.mul_sum]
    calc ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, z ^ n * τ m
        = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, τ m * ((fwdDiff z)^[n] (P n)) (x - (m : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' : (m : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hm).2
          rw [(bspline z hz n hn1 (x - m)).2.2 (by linarith)]
          ring
      _ ≤ ∑ m ∈ Finset.Icc 1 M, τ m * ((fwdDiff z)^[n] (P n)) (x - (m : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hxM)
          intro m _ _
          exact mul_nonneg (hτ0 m) (bspline z hz n hn1 _).1
  · -- upper bound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [mul_comm (z ^ n)]
    exact mul_le_mul_of_nonneg_left (bspline z hz n hn1 _).2.1 (hτ0 m)
