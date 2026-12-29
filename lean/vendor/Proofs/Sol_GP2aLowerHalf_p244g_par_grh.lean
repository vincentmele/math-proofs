/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_par_grh`, Prove2Me theorem ff540c81-f96b-5ad0-9d06-c26eafcab67d
  https://prove2.me/theorems/ff540c81-f96b-5ad0-9d06-c26eafcab67d
Submission 64d29e90-472a-4c10-af2e-cca1e79ab3e4 by vincentmele,
  submitted 2026-12-27 13:18 UTC, accepted 2026-12-27 13:20 UTC.
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_par_grh`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open GP2aLowerHalf

set_option maxHeartbeats 1000000 in
/-- The parameter system (8.1) of the source near `ν₀ ∈ (1/2, 1)`: `J = (ν₀ − t, ν₀ + t)`, `μ = ν₀ − 2t`,
`s = ν₀ − 7t/4`, `ν' = ν₀ − 3t/2`, passengers at level `θ = 1/2 − t` and loss `ε' = t`, for one small `t`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_par_grh (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ s ν' θ ε' : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 0 < μ ∧ 1 - a < μ ∧ μ < s ∧ s < ν' ∧
      ν' < a ∧ 3 / 4 * ν' < s ∧ 0 < θ ∧ θ < 1 / 2 ∧ 0 < ε' ∧ ε' < 1 ∧
      0 < θ * (1 - (1 - a) / μ - 3 * ε') ∧ 1 - 1 / (2 * b) - ε < θ * (1 - (1 - a) / μ - 3 * ε') := by
  obtain ⟨hν₁, hν₂⟩ := hν₀
  have hν0 : 0 < ν₀ := by linarith
  have hν0' : ν₀ ≠ 0 := hν0.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 - ν₀) / ν₀ := ⟨_, rfl⟩
  have huν : u * ν₀ = 1 - ν₀ := by rw [hu]; field_simp
  have hu1 : u < 1 := by rw [hu, div_lt_one hν0]; linarith
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg (by linarith) hν0.le
  have hhalf : 1 / 2 * (1 - u) = 1 - 1 / (2 * ν₀) := by rw [hu]; field_simp; ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 / ν₀ := ⟨_, rfl⟩
  have hKν : K * ν₀ = 6 := by rw [hK]; field_simp
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨Kp, hKp⟩ : ∃ K : ℝ, K = 1 / (2 * ν₀ ^ 2) := ⟨_, rfl⟩
  have hKp0 : 0 ≤ Kp := by rw [hKp]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + (K + 3) / 2 := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; linarith
  have hg : 0 < 1 - 1 / (2 * ν₀) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (min (min (ν₀ / 4) ((1 - ν₀) / 2)) (min ((2 * ν₀ - 1) / 4) (1 / 4)))
      (min (ε / (2 * (Kp + G))) ((1 - 1 / (2 * ν₀)) / (2 * G))) := ⟨_, rfl⟩
  have hKG : 0 < 2 * (Kp + G) := by linarith
  have hG2 : 0 < 2 * G := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num)))
      (lt_min (div_pos hε hKG) (div_pos hg hG2))
  have ht1 : t ≤ ν₀ / 4 := by
    rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht2 : t ≤ (1 - ν₀) / 2 := by
    rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht3 : t ≤ (2 * ν₀ - 1) / 4 := by
    rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht4 : t ≤ 1 / 4 := by
    rw [ht]; exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht5 : t * (2 * (Kp + G)) ≤ ε := by
    have : t ≤ ε / (2 * (Kp + G)) := by
      rw [ht]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    rwa [le_div_iff₀ hKG] at this
  have ht6 : t * (2 * G) ≤ 1 - 1 / (2 * ν₀) := by
    have : t ≤ (1 - 1 / (2 * ν₀)) / (2 * G) := by
      rw [ht]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ hG2] at this
  -- the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ν₀ - t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ν₀ + t := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ν₀ - 2 * t := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hμν : ν₀ / 2 ≤ μ := by rw [hμ]; linarith
  -- `(1 − a)/μ ≤ u + K t`
  have hA : (1 - a) / μ ≤ u + K * t := by
    rw [div_le_iff₀ hμ0]
    have e1 : u * μ = 1 - ν₀ - 2 * t * u := by rw [hμ]; linarith [huν]
    have e2 : 3 * t ≤ K * t * μ := by
      have h' := mul_le_mul_of_nonneg_left hμν (mul_nonneg hK0 ht0.le)
      have e : K * t * (ν₀ / 2) = 3 * t := by
        have : K * t * (ν₀ / 2) = (K * ν₀) * t / 2 := by ring
        rw [this, hKν]; ring
      linarith
    have e3 : 2 * t * u ≤ 2 * t := by
      have := mul_le_mul_of_nonneg_left hu1.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le)
      linarith
    linarith
  -- `θ(1 − (1−a)/μ − 3ε') ≥ (1 − 1/(2ν₀)) − G t`
  have hlow : 1 - 1 / (2 * ν₀) - G * t ≤ (1 / 2 - t) * (1 - (1 - a) / μ - 3 * t) := by
    have h1 : 1 - u - (K + 3) * t ≤ 1 - (1 - a) / μ - 3 * t := by linarith
    have h2 : 0 ≤ 1 / 2 - t := by linarith
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ t * ((K + 3) * t) := by positivity
    have h5 : t * (1 - u) ≤ t := by
      have := mul_le_mul_of_nonneg_left (show 1 - u ≤ 1 by linarith) ht0.le
      linarith
    rw [hG]
    linarith [hhalf, h3, h4, h5]
  have hBb : 1 / (2 * ν₀) - 1 / (2 * b) ≤ Kp * t := by
    have hb0' : ν₀ + t ≠ 0 := by linarith
    have e : 1 / (2 * ν₀) - 1 / (2 * b) = t / (2 * ν₀ * b) := by rw [hb]; field_simp; ring
    rw [e, hKp, one_div_mul_eq_div]
    have hsq : 2 * ν₀ ^ 2 ≤ 2 * ν₀ * b := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact div_le_div_of_nonneg_left ht0.le (by positivity) hsq
  refine ⟨a, b, μ, ν₀ - 7 / 4 * t, ν₀ - 3 / 2 * t, 1 / 2 - t, t, by linarith, by linarith, by linarith,
    by linarith, hμ0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, ht0, by linarith, ?_, ?_⟩
  · linarith
  · have := mul_nonneg hKp0 ht0.le
    have := mul_pos hG0 ht0
    linarith
