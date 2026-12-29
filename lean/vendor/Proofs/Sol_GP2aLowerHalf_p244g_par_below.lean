/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_par_below`, Prove2Me theorem 47422fb5-3565-5b8d-bf8a-c3dbc37e16a1
  https://prove2.me/theorems/47422fb5-3565-5b8d-bf8a-c3dbc37e16a1
Submission 4808df5a-fa07-44df-b740-457a5cdc0d85 by vincentmele,
  submitted 2026-12-27 13:17 UTC, accepted 2026-12-27 13:19 UTC.
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_par_below`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open GP2aLowerHalf

/-- The parameter system (8.3) of the source near `ν₀ ∈ (1/3, 1/2]`, with `B₂ = 2 + t`, `μ = 2ν₀ − 3t`,
`J = (ν₀ − t, ν₀ + t)`, `1/B₁ = (1 − a)/μ + t`, for one small `t`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_par_below (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ ν' B₁ B₂ : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 2 < B₂ ∧ 0 < μ ∧ μ < 1 ∧ 1 - a < μ ∧
      μ * (1 - 1 / B₂) < ν' ∧ ν' < a ∧ ν' + μ / B₂ < 1 ∧ μ / B₂ < 1 - b ∧ 1 < B₁ ∧
      B₁ * (1 - a) < μ ∧ (3 * b - 1) / (2 * b) - ε / 2 < 1 - 1 / B₁ := by
  obtain ⟨hν₁, hν₂⟩ := hν₀
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (min (1 / 42) ((3 * ν₀ - 1) / 20)) (ε / 100) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have ht1 : t ≤ 1 / 42 := by rw [ht]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have ht2 : t ≤ (3 * ν₀ - 1) / 20 := by rw [ht]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have ht3 : t ≤ ε / 100 := by rw [ht]; exact min_le_right _ _
  have hν0 : 0 < ν₀ := by linarith
  -- the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ν₀ - t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ν₀ + t := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 2 * ν₀ - 3 * t := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = 2 + t := ⟨_, rfl⟩
  have hB₂0 : 0 < B₂ := by linarith
  have hiB₂ : 1 - 1 / B₂ = (1 + t) / (2 + t) := by rw [hB₂]; field_simp; ring
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = μ * (1 - 1 / B₂) := ⟨_, rfl⟩
  have hca : c < a := by
    rw [hc, hiB₂, mul_div_assoc', div_lt_iff₀ (by linarith), hμ, ha]
    nlinarith [mul_pos ht0 (show 0 < 1 - ν₀ + 2 * t by linarith)]
  have hc0 : 0 < c := by
    rw [hc, hiB₂]; exact mul_pos hμ0 (div_pos (by linarith) (by linarith))
  obtain ⟨ν', hν'⟩ : ∃ ν' : ℝ, ν' = (c + a) / 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 - ν₀) / (2 * ν₀) := ⟨_, rfl⟩
  have hu2 : u * (2 * ν₀) = 1 - ν₀ := by rw [hu]; field_simp
  have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
  have h1a : 0 < 1 - a := by linarith
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℝ, r = (1 - a) / μ + t := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by rw [hr₁]; exact add_pos (div_pos h1a hμ0) ht0
  have hμd : μ * ((1 - a) / μ) = 1 - a := by field_simp
  -- `(1 − a)/μ ≤ u + 14t`
  have hA : (1 - a) / μ ≤ u + 14 * t := by
    rw [div_le_iff₀ hμ0]
    have h14 : 1 + 3 * u - 14 * μ ≤ 0 := by linarith
    have h' : t * (1 + 3 * u - 14 * μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le h14
    have e : u * μ = 1 - ν₀ - 3 * t * u := by rw [hμ]; linarith [hu2]
    linarith
  refine ⟨a, b, μ, ν', 1 / r₁, B₂, by linarith, by linarith, by linarith, by linarith, by linarith,
    hμ0, by linarith, by linarith, by rw [← hc]; linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ν' + μ/B₂ < 1`
    have h1 : μ / B₂ ≤ ν₀ := by
      rw [div_le_iff₀ hB₂0, hμ, hB₂]; nlinarith [mul_pos hν0 ht0]
    linarith
  · -- `μ/B₂ < 1 − b`
    rw [div_lt_iff₀ hB₂0, hμ, hB₂, hb]
    nlinarith [mul_pos ht0 (show 0 < 2 - ν₀ - t by linarith)]
  · -- `1 < B₁`
    rw [lt_div_iff₀ hr₁0, one_mul]
    have h' : (1 - a) / μ < 1 - t := by
      rw [div_lt_iff₀ hμ0, hμ, ha]
      nlinarith [mul_le_mul_of_nonneg_right hν₂ ht0.le, sq_nonneg t]
    linarith
  · -- `B₁ (1 − a) < μ`
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hr₁0, hr₁, mul_add, hμd]
    nlinarith [mul_pos hμ0 ht0]
  · -- the exponent
    rw [one_div_one_div]
    have hB : (3 * b - 1) / (2 * b) ≤ 1 - u + 5 * t := by
      have hb0 : 0 < 2 * b := by linarith
      rw [div_le_iff₀ hb0]
      have h10 : 1 + 2 * u - 10 * b ≤ 0 := by linarith
      have h' : t * (1 + 2 * u - 10 * b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le h10
      have e : u * (2 * b) = 1 - ν₀ + 2 * t * u := by rw [hb]; linarith [hu2]
      linarith
    rw [hr₁]
    linarith
