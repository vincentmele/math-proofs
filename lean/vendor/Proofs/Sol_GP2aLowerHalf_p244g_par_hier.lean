/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_par_hier`, Prove2Me theorem 8e1e4d12-cf55-569a-9df3-73591d74b2c6
  https://prove2.me/theorems/8e1e4d12-cf55-569a-9df3-73591d74b2c6
Submission fd80f0b8-93a2-48c6-abfc-dd7638e552ed by vincentmele,
  submitted 2026-12-27 13:19 UTC, accepted 2026-12-27 13:21 UTC.
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_par_hier`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open GP2aLowerHalf

set_option maxHeartbeats 1000000 in
/-- The parameter system (8.2) of the source near `ν₀ ∈ (1/(1+2θ), 1/(2θ)]`, with `β₀ = 2θ/(2θ−1)`,
`B₂ = β₀ + t`, `μ = 2θν₀ − (β₀+1)t`, `J = (ν₀ − t, ν₀ + t)`, `1/B₁ = (1 − a)/μ + t`, for one small `t`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_par_hier (θ : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1) (ν₀ : ℝ)
    (hν₀ : ν₀ ∈ Set.Ioc (1 / (1 + 2 * θ)) (1 / (2 * θ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ ν' B₁ B₂ : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 2 < B₂ ∧ 1 / 2 < θ * (1 - 1 / B₂) ∧
      0 < μ ∧ μ < 1 ∧ 1 - a < μ ∧ μ * (1 - 1 / B₂) < ν' ∧ ν' < a ∧ ν' + μ / B₂ < 1 ∧
      μ / B₂ < 1 - b ∧ 1 < B₁ ∧ B₁ * (1 - a) < μ ∧
      θ + 1 / 2 - 1 / (2 * b) - ε / 2 < θ * (1 - 1 / B₁) := by
  obtain ⟨hν₁, hν₂⟩ := hν₀
  have hθ0 : 0 < θ := by linarith
  have hs0 : 0 < 2 * θ - 1 := by linarith
  have h12 : 0 < 1 + 2 * θ := by linarith
  rw [div_lt_iff₀ h12] at hν₁
  rw [le_div_iff₀ (by linarith)] at hν₂
  have hν0 : 0 < ν₀ := by nlinarith
  have hν1 : ν₀ < 1 := by nlinarith
  have hs0' : 2 * θ - 1 ≠ 0 := hs0.ne'
  have hθ0' : θ ≠ 0 := hθ0.ne'
  have hν0' : ν₀ ≠ 0 := hν0.ne'
  obtain ⟨g₀, hg₀⟩ : ∃ g : ℝ, g = ν₀ * (1 + 2 * θ) - 1 := ⟨_, rfl⟩
  have hg₀0 : 0 < g₀ := by rw [hg₀]; linarith
  obtain ⟨β₀, hβ₀⟩ : ∃ β : ℝ, β = 2 * θ / (2 * θ - 1) := ⟨_, rfl⟩
  have hβs : β₀ * (2 * θ - 1) = 2 * θ := by rw [hβ₀]; field_simp
  have hβ2 : 2 < β₀ := by rw [hβ₀, lt_div_iff₀ hs0]; linarith
  have hid : 2 * θ * ν₀ * (β₀ - 1) = ν₀ * β₀ := by linear_combination ν₀ * hβs
  have hβν : ν₀ * (2 * θ - 1) * β₀ = 2 * θ * ν₀ := by linear_combination ν₀ * hβs
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 - ν₀) / (2 * θ * ν₀) := ⟨_, rfl⟩
  have hθν : 0 < θ * ν₀ := mul_pos hθ0 hν0
  have hu2 : u * (2 * θ * ν₀) = 1 - ν₀ := by rw [hu]; field_simp
  have hu1 : u < 1 := by rw [hu, div_lt_one (by positivity)]; linarith
  have hθu : θ * u = 1 / (2 * ν₀) - 1 / 2 := by rw [hu]; field_simp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (β₀ + 3) / (θ * ν₀) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact div_nonneg (by linarith) hθν.le
  have hKθ : K * (θ * ν₀) = β₀ + 3 := by rw [hK]; field_simp
  obtain ⟨Kp, hKp⟩ : ∃ K : ℝ, K = 1 / (2 * ν₀ ^ 2) := ⟨_, rfl⟩
  have hKp0 : 0 ≤ Kp := by rw [hKp]; positivity
  -- the step `t`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (min (min (ν₀ / 2) ((1 - ν₀) / 2))
      (min (θ * ν₀ / (β₀ + 1)) (g₀ / (2 * (β₀ + 3))))) (ε / (4 * (Kp + θ * (K + 1)))) := ⟨_, rfl⟩
  have hβ1 : 0 < β₀ + 1 := by linarith
  have hβ3 : 0 < 2 * (β₀ + 3) := by linarith
  have hKK : 0 < 4 * (Kp + θ * (K + 1)) := by
    have := mul_pos hθ0 (show (0 : ℝ) < K + 1 by linarith)
    linarith
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min (div_pos hθν hβ1)
      (div_pos hg₀0 hβ3))) (div_pos hε hKK)
  have ht1 : t ≤ ν₀ / 2 := by
    rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht2 : t ≤ (1 - ν₀) / 2 := by
    rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht3 : t * (β₀ + 1) ≤ θ * ν₀ := by
    have : t ≤ θ * ν₀ / (β₀ + 1) := by
      rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    rwa [le_div_iff₀ hβ1] at this
  have ht4 : t * (2 * (β₀ + 3)) ≤ g₀ := by
    have : t ≤ g₀ / (2 * (β₀ + 3)) := by
      rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rwa [le_div_iff₀ hβ3] at this
  have ht5 : t * (4 * (Kp + θ * (K + 1))) ≤ ε := by
    have : t ≤ ε / (4 * (Kp + θ * (K + 1))) := by rw [ht]; exact min_le_right _ _
    rwa [le_div_iff₀ hKK] at this
  -- the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ν₀ - t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ν₀ + t := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 2 * θ * ν₀ - (β₀ + 1) * t := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = β₀ + t := ⟨_, rfl⟩
  have hB₂0 : 0 < B₂ := by linarith
  have hμθ : θ * ν₀ ≤ μ := by rw [hμ]; linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le hθν hμθ
  have hμ1 : μ < 1 := by
    have := mul_pos hβ1 ht0
    rw [hμ]; linarith
  have hiB₂ : 1 - 1 / B₂ = (β₀ - 1 + t) / (β₀ + t) := by rw [hB₂]; field_simp; ring
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = μ * (1 - 1 / B₂) := ⟨_, rfl⟩
  have hca : c < a := by
    have hp1 : 0 < t * (β₀ ^ 2 - β₀ - 1 - (2 * θ - 1) * ν₀) := by
      refine mul_pos ht0 ?_
      have e0 := mul_pos (show 0 < β₀ - 2 by linarith) hβ1
      have e1 : 2 < β₀ * (β₀ - 1) := by linarith
      have e2 : (2 * θ - 1) * ν₀ < 1 := by linarith
      linarith
    have hp2 : 0 ≤ β₀ * t ^ 2 := by positivity
    rw [hc, hiB₂, mul_div_assoc', div_lt_iff₀ (by linarith), hμ, ha]
    linarith [hid, hp1, hp2]
  have hc0 : 0 < c := by
    rw [hc, hiB₂]; exact mul_pos hμ0 (div_pos (by linarith) (by linarith))
  obtain ⟨ν', hν'⟩ : ∃ ν' : ℝ, ν' = (c + a) / 2 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℝ, r = (1 - a) / μ + t := ⟨_, rfl⟩
  have h1a : 0 < 1 - a := by linarith
  have hr₁0 : 0 < r₁ := by rw [hr₁]; exact add_pos (div_pos h1a hμ0) ht0
  have hμd : μ * ((1 - a) / μ) = 1 - a := by field_simp
  refine ⟨a, b, μ, ν', 1 / r₁, B₂, by linarith, by linarith, by linarith, by linarith, by linarith,
    ?_, hμ0, hμ1, ?_, by rw [← hc]; linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · -- `θ (1 − 1/B₂) > 1/2`
    have h1 : 1 / B₂ < 1 / β₀ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have h2 : θ * (1 - 1 / β₀) = 1 / 2 := by
      rw [hβ₀]; field_simp; ring
    have h3 := mul_lt_mul_of_pos_left h1 hθ0
    linarith
  · -- `1 − a < μ`
    have := mul_pos ht0 (show (0 : ℝ) < β₀ + 4 by linarith)
    rw [hg₀] at ht4
    rw [ha, hμ]; linarith
  · -- `ν' + μ/B₂ < 1`
    have h1 : μ / B₂ ≤ ν₀ * (2 * θ - 1) := by
      rw [div_le_iff₀ hB₂0, hμ, hB₂]
      have : 0 ≤ ν₀ * (2 * θ - 1) * t := by positivity
      have := mul_nonneg hβ1.le ht0.le
      linarith [hβν]
    linarith
  · -- `μ/B₂ < 1 − b`
    have hq1 : 0 ≤ β₀ * (1 - 2 * θ * ν₀) := mul_nonneg (by linarith) (by linarith)
    have hq2 : 0 < t * (2 - ν₀ - t) := mul_pos ht0 (by linarith)
    rw [div_lt_iff₀ hB₂0, hμ, hB₂, hb]
    linarith [hβν, hq1, hq2]
  · -- `1 < B₁`
    rw [lt_div_iff₀ hr₁0, one_mul]
    have htμ : t * μ ≤ t := mul_le_of_le_one_right ht0.le hμ1.le
    have h' : (1 - a) / μ < 1 - t := by
      rw [div_lt_iff₀ hμ0]
      rw [hg₀] at ht4
      have := mul_pos ht0 (show (0 : ℝ) < β₀ + 3 by linarith)
      linarith
    linarith
  · -- `B₁ (1 − a) < μ`
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hr₁0, hr₁, mul_add, hμd]
    linarith [mul_pos hμ0 ht0]
  · -- the exponent
    rw [one_div_one_div]
    have hA : (1 - a) / μ ≤ u + K * t := by
      rw [div_le_iff₀ hμ0]
      have e1 : u * μ = 1 - ν₀ - (β₀ + 1) * t * u := by rw [hμ]; linarith [hu2]
      have e2 : (β₀ + 3) * t ≤ K * t * μ := by
        have h' := mul_le_mul_of_nonneg_left hμθ (mul_nonneg hK0 ht0.le)
        have e : K * t * (θ * ν₀) = (β₀ + 3) * t := by rw [mul_right_comm, hKθ]
        linarith
      have e3 : (β₀ + 1) * t * u ≤ (β₀ + 1) * t := by
        have := mul_le_mul_of_nonneg_left hu1.le (mul_nonneg hβ1.le ht0.le)
        linarith
      linarith
    have hBb : 1 / (2 * ν₀) - 1 / (2 * b) ≤ Kp * t := by
      have hb0 : 0 < b := by linarith
      have hb0' : ν₀ + t ≠ 0 := by linarith
      have e : 1 / (2 * ν₀) - 1 / (2 * b) = t / (2 * ν₀ * b) := by rw [hb]; field_simp; ring
      rw [e, hKp, one_div_mul_eq_div]
      have hsq : 2 * ν₀ ^ 2 ≤ 2 * ν₀ * b := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact div_le_div_of_nonneg_left ht0.le (by positivity) hsq
    have hθA := mul_le_mul_of_nonneg_left hA hθ0.le
    rw [hr₁]
    linarith
