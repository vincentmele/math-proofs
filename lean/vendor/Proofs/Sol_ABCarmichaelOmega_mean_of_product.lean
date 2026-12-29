/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.mean_of_product`, Prove2Me theorem 4667e299-d154-5625-82dc-c76a38fd57b6
  https://prove2.me/theorems/4667e299-d154-5625-82dc-c76a38fd57b6
Submission 1f8be9d8-a624-4e69-97ec-6e5a74ff0408 by vincentmele,
  submitted 2026-12-25 00:51 UTC, accepted 2026-12-25 00:52 UTC.
Statement by vincentmele, published 2026-12-25 00:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_mean_of_product`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p212b_one_factor
import Theorems.Thm_ABCarmichaelOmega_p212b_gaussian
open ABCarmichael

namespace P212bMean

open ABCarmichaelOmega

private lemma phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private lemma cont_g (ρ : ℝ) (z : ℂ) (N : ℕ) :
    Continuous fun θ : ℝ => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N := by
  have := phase_cont
  fun_prop

/-- Arithmetic-geometric mean inequality for `N` non-negative numbers, in the form
`∏ x_i ≤ N⁻¹ ∑ x_i ^ N`. -/
private lemma prod_le_mean_pow (N : ℕ) (hN : 1 ≤ N) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ (N : ℝ)⁻¹ * ∑ i, x i ^ N := by
  have hN0 : N ≠ 0 := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin N))
    (fun _ => (N : ℝ)⁻¹) (fun i => x i ^ N) (fun i _ => inv_nonneg.2 (Nat.cast_nonneg N))
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hNr])
    (fun i _ => pow_nonneg (hx i) N)
  have e : ∏ i : Fin N, (x i ^ N) ^ ((N : ℝ)⁻¹) = ∏ i, x i :=
    Finset.prod_congr rfl fun i _ => Real.pow_rpow_inv_natCast (hx i) hN0
  calc ∏ i, x i = ∏ i : Fin N, (x i ^ N) ^ ((N : ℝ)⁻¹) := e.symm
    _ ≤ ∑ i : Fin N, (N : ℝ)⁻¹ * x i ^ N := h
    _ = (N : ℝ)⁻¹ * ∑ i, x i ^ N := by rw [Finset.mul_sum]

private theorem prod_integral_le (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ∏ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖) ≤
      ∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N := by
  have hNr : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  have hphase := phase_cont
  have hcont : Continuous fun θ : ℝ => ∏ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖ := by
    fun_prop
  have hsumc : ∀ i ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun θ : ℝ => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖ ^ N) MeasureTheory.volume 0 1 :=
    fun i _ => (cont_g ρ (z i) N).intervalIntegrable _ _
  have hsumcont : Continuous fun θ : ℝ =>
      (N : ℝ)⁻¹ * ∑ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖ ^ N := by
    fun_prop
  calc (∫ θ in (0 : ℝ)..1, ∏ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖)
      ≤ ∫ θ in (0 : ℝ)..1,
          (N : ℝ)⁻¹ * ∑ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖ ^ N :=
        intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
          (hsumcont.intervalIntegrable _ _)
          (fun θ _ => prod_le_mean_pow N hN _ (fun i => norm_nonneg _))
    _ = (N : ℝ)⁻¹ * ∑ i, ∫ θ in (0 : ℝ)..1,
          ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖ ^ N := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hsumc]
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ∫ θ in (0 : ℝ)..1,
          ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        exact ABCarmichaelOmega.p212b_one_factor N ρ (z i) (hz i)
    _ = ∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end P212bMean

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_mean_of_product (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ∏ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * ABCarmichaelOmega.phase θ‖) ≤
        (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ABCarmichaelOmega.phase θ‖ ^ N) ∧
      (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * ABCarmichaelOmega.phase θ‖ ^ N) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) :=
  ⟨P212bMean.prod_integral_le N hN ρ z hz, ABCarmichaelOmega.p212b_gaussian N hN ρ hρ0 hρ1⟩
