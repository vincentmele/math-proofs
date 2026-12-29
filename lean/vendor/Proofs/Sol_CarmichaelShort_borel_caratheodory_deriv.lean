/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.borel_caratheodory_deriv`, Prove2Me theorem 0d495850-780e-5600-9ab6-e80f38e48f56
  https://prove2.me/theorems/0d495850-780e-5600-9ab6-e80f38e48f56
Submission b863c7fc-01e4-46a8-9a94-fcd3d0971d02 by vincentmele,
  submitted 2026-12-23 06:30 UTC, accepted 2026-12-23 06:31 UTC.
Statement by vincentmele, published 2026-12-22 21:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_borel_caratheodory_deriv`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



theorem _root_.P2MRelease.sol_CarmichaelShort_borel_caratheodory_deriv {F : ℂ → ℂ} {z₀ : ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hF : DifferentiableOn ℂ F (Metric.ball z₀ R)) (h0 : F z₀ = 0)
    (hre : ∀ z ∈ Metric.ball z₀ R, (F z).re ≤ A) :
    ∀ z ∈ Metric.ball z₀ R, ‖deriv F z‖ ≤ 8 * A * R / (R - ‖z - z₀‖) ^ 2 := by
  intro z hz
  have hzR : ‖z - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  set r := ‖z - z₀‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hRr : 0 < R - r := by linarith
  have hshift : ∀ w, w ∈ Metric.ball z₀ R ↔ w - z₀ ∈ Metric.ball (0:ℂ) R := by
    intro w; simp [Metric.mem_ball, dist_eq_norm]
  -- Borel-Caratheodory for the translate
  have hbc : ∀ w ∈ Metric.ball z₀ R, ‖F w‖ ≤ 2 * A * ‖w - z₀‖ / (R - ‖w - z₀‖) := by
    intro w hw
    have hg : DifferentiableOn ℂ (fun u => F (u + z₀)) (Metric.ball (0:ℂ) R) := by
      refine hF.comp (differentiableOn_id.add_const z₀) ?_
      intro u hu
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hmaps : Set.MapsTo (fun u => F (u + z₀)) (Metric.ball (0:ℂ) R) {z | z.re ≤ A} := by
      intro u hu
      apply hre
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have := Complex.borelCaratheodory_zero (f := fun u => F (u + z₀)) hA hg hmaps hR
      ((hshift w).1 hw) (by simpa using h0)
    simpa using this
  set ρ := (R - r) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : Metric.closedBall z ρ ⊆ Metric.ball z₀ R := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ < R := by rw [← hr]; linarith
  have hdc : DiffContOnCl ℂ F (Metric.ball z ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hρ0.ne']
    exact hF.mono hsub
  have hC : ∀ w ∈ Metric.sphere z ρ, ‖F w‖ ≤ 4 * A * R / (R - r) := by
    intro w hw
    have hw' : w ∈ Metric.closedBall z ρ := Metric.sphere_subset_closedBall hw
    have hwz : ‖w - z‖ = ρ := by simpa [dist_eq_norm] using hw
    have hs : ‖w - z₀‖ ≤ (R + r) / 2 := by
      calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
        _ = (R + r) / 2 := by rw [hwz, ← hr, hρ]; ring
    have hs0 : 0 ≤ ‖w - z₀‖ := norm_nonneg _
    have ht : 0 < R - (R + r) / 2 := by linarith
    have h1 := hbc w (hsub hw')
    have h2 : ‖w - z₀‖ / (R - ‖w - z₀‖) ≤ ((R + r) / 2) / (R - (R + r) / 2) := by
      apply div_le_div₀ (by linarith) hs ht
      linarith
    have h3 : ((R + r) / 2) / (R - (R + r) / 2) = (R + r) / (R - r) := by
      rw [show R - (R + r) / 2 = (R - r) / 2 by ring]
      have hne := hRr.ne'
      field_simp
    calc ‖F w‖ ≤ 2 * A * ‖w - z₀‖ / (R - ‖w - z₀‖) := h1
      _ = 2 * A * (‖w - z₀‖ / (R - ‖w - z₀‖)) := by ring
      _ ≤ 2 * A * ((R + r) / (R - r)) := by rw [← h3]; gcongr
      _ = 2 * A * (R + r) / (R - r) := by ring
      _ ≤ 4 * A * R / (R - r) := by
        apply div_le_div_of_nonneg_right _ hRr.le
        nlinarith
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdc hC
  calc ‖deriv F z‖ ≤ 4 * A * R / (R - r) / ρ := this
    _ = 8 * A * R / (R - r) ^ 2 := by
      have hne := hRr.ne'
      rw [hρ]; field_simp; ring
