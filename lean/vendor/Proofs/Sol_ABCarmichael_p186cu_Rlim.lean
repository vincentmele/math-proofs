/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_Rlim`, Prove2Me theorem 68218c1c-bb4c-5b26-899e-7db9906c8c58
  https://prove2.me/theorems/68218c1c-bb4c-5b26-899e-7db9906c8c58
Submission b4073935-4517-49cb-bcc0-42a1c3d61f49 by vincentmele,
  submitted 2026-12-23 07:58 UTC, accepted 2026-12-23 07:59 UTC.
Statement by vincentmele, published 2026-12-23 07:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_Rlim`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ArtinPrimitiveRoots_mertens_prime_reciprocals
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186cu_Rlim_aux (A Cd C₁ E₀ η β δ : ℝ) (hA : 0 < A) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E₀)
    (hη : 0 < η) (hη2 : η < 1 / 2) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (hδ : 0 < δ) :
    ∃ σ δ₂ : ℝ, 0 < σ ∧ 3 * σ < 1 / 2 - η ∧ 0 < δ₂ ∧ δ₂ < A ∧ ∀ᶠ x : ℝ in atTop,
      (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * (1 + 1 / (x ^ β - 1)) *
        (((x + 1) * (A + σ) + x ^ (1 - σ) * (C₁ * Real.log x)) *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
          (x + 1) * Cd *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p)) ≤
      (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
        (x / (Real.log x + Real.log 2) * (A - δ₂) - E₀ * (x / Real.log x ^ 2)) := by
  set c₀ : ℝ := 4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) with hc₀
  have hθ : 0 < 1 / 2 - η := by linarith
  have hL : 0 < Real.log ((1 / 2 + η) / β) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hβ0]; linarith
  have hc0 : 0 ≤ c₀ := by
    rw [hc₀]
    have : 0 < 1 - 2 * η := by linarith
    positivity
  -- continuity in σ
  set Λ : ℝ → ℝ := fun σ => (2 + σ) / (1 / 2 - η - 3 * σ) *
      ((A + σ) * Real.log ((1 / 2 + η + σ) / β) + Cd * Real.log ((1 / 2 + η + σ) / (1 / 2 + η - σ))) with hΛ
  have hΛ0 : Λ 0 = c₀ * A := by
    simp only [hΛ]
    have e1 : (1 / 2 + η + 0 : ℝ) / (1 / 2 + η - 0) = 1 := by
      have : (0 : ℝ) < 1 / 2 + η := by linarith
      rw [add_zero, sub_zero]; exact div_self (ne_of_gt this)
    have e2 : (2 + 0 : ℝ) / (1 / 2 - η - 3 * 0) = 4 / (1 - 2 * η) := by
      have : (1 - 2 * η) ≠ 0 := by intro h; linarith
      rw [mul_zero, sub_zero, add_zero, show (1 / 2 - η : ℝ) = (1 - 2 * η) / 2 by ring]
      field_simp
      ring
    have e3 : (1 / 2 + η + 0 : ℝ) = 1 / 2 + η := by ring
    rw [e1, e2, e3, Real.log_one, mul_zero, add_zero, hc₀]
    ring
  have hcont : ContinuousAt Λ 0 := by
    have h1 : ContinuousAt (fun σ : ℝ => (2 + σ) / (1 / 2 - η - 3 * σ)) 0 := by
      apply ContinuousAt.div
      · exact continuousAt_const.add continuousAt_id
      · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      · simp; linarith
    have h2 : ContinuousAt (fun σ : ℝ => Real.log ((1 / 2 + η + σ) / β)) 0 := by
      apply ContinuousAt.log
      · exact (continuousAt_const.add continuousAt_id).div_const _
      · have : (0 : ℝ) < (1 / 2 + η + 0) / β := div_pos (by linarith) hβ0
        simpa using this.ne'
    have h3 : ContinuousAt (fun σ : ℝ => Real.log ((1 / 2 + η + σ) / (1 / 2 + η - σ))) 0 := by
      apply ContinuousAt.log
      · apply ContinuousAt.div
        · exact continuousAt_const.add continuousAt_id
        · exact continuousAt_const.sub continuousAt_id
        · simp; linarith
      · have : (0 : ℝ) < (1 / 2 + η + 0) / (1 / 2 + η - 0) := div_pos (by linarith) (by linarith)
        simpa using this.ne'
    exact h1.mul (((continuousAt_const.add continuousAt_id).mul h2).add (continuousAt_const.mul h3))
  have hlt : Λ 0 < (c₀ + δ / 2) * A := by rw [hΛ0]; nlinarith
  have hev := hcont.eventually (eventually_lt_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set σ : ℝ := min (ε / 2) ((1 / 2 - η) / 8) with hσ
  have hσ0 : 0 < σ := lt_min (by linarith) (by linarith)
  have hσ1 : σ ≤ (1 / 2 - η) / 8 := min_le_right _ _
  have hΛσ : Λ σ < (c₀ + δ / 2) * A := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ0]
    have := min_le_left (ε / 2) ((1 / 2 - η) / 8); linarith
  set δ₂ : ℝ := δ * A / (4 * (c₀ + δ)) with hδ₂
  have hδ₂pos : 0 < δ₂ := by positivity
  have hδ₂A : δ₂ < A := by
    rw [hδ₂, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨σ, δ₂, hσ0, by linarith, hδ₂pos, hδ₂A, ?_⟩
  have hθ' : 0 < 1 / 2 - η - 3 * σ := by linarith
  have hβe : β < 1 / 2 + η + σ := by linarith
  have he0 : 0 < 1 / 2 + η - σ := by linarith
  have hee : 1 / 2 + η - σ < 1 / 2 + η + σ := by linarith
  have hT1 := ArtinPrimitiveRoots.mertens_prime_reciprocals β (1 / 2 + η + σ) hβ0 hβe
  have hT2 := ArtinPrimitiveRoots.mertens_prime_reciprocals (1 / 2 + η - σ) (1 / 2 + η + σ) he0 hee
  have hlam : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hEps : Tendsto (fun x : ℝ => 1 + 1 / (x ^ β - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x ^ β - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) (tendsto_rpow_atTop hβ0) |>.congr (fun x => by ring)
    have h2 := h1.inv_tendsto_atTop
    have h3 : Tendsto (fun x : ℝ => 1 + (x ^ β - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h2
    rw [add_zero] at h3
    simpa [one_div] using h3
  have hinv : Tendsto (fun x : ℝ => 1 + 1 / x) atTop (𝓝 1) := by
    have h3 : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at h3
    simpa [one_div] using h3
  have hzl : Tendsto (fun x : ℝ => Real.log x / x ^ σ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hσ0).tendsto_div_nhds_zero
  set T1 : ℝ → ℝ := fun x => ∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p with hT1def
  set T2 : ℝ → ℝ := fun x => ∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p with hT2def
  set G1 : ℝ → ℝ := fun x => (2 + σ) / (1 / 2 - η - 3 * σ) * (1 + 1 / (x ^ β - 1)) *
      (((1 + 1 / x) * (A + σ) + (Real.log x / x ^ σ) * C₁) * T1 x + (1 + 1 / x) * Cd * T2 x) with hG1
  set G2 : ℝ → ℝ := fun x => (A - δ₂) * (Real.log x / (Real.log x + Real.log 2)) - E₀ / Real.log x with hG2
  have hG1lim : Tendsto G1 atTop (𝓝 (Λ σ)) := by
    have h1 : Tendsto (fun x : ℝ => ((1 + 1 / x) * (A + σ) + (Real.log x / x ^ σ) * C₁) * T1 x +
        (1 + 1 / x) * Cd * T2 x) atTop
        (𝓝 ((1 * (A + σ) + 0 * C₁) * Real.log ((1 / 2 + η + σ) / β) +
          1 * Cd * Real.log ((1 / 2 + η + σ) / (1 / 2 + η - σ)))) := by
      apply Tendsto.add
      · exact ((hinv.mul tendsto_const_nhds).add (hzl.mul tendsto_const_nhds)).mul hT1
      · exact (hinv.mul tendsto_const_nhds).mul hT2
    have h2 := (tendsto_const_nhds (x := (2 + σ) / (1 / 2 - η - 3 * σ))).mul hEps |>.mul h1
    convert h2 using 2
    simp only [hΛ]
    ring
  have hG2lim : Tendsto G2 atTop (𝓝 (A - δ₂)) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / (Real.log x + Real.log 2)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ => 1 + Real.log 2 / Real.log x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds hlam)
      rw [add_zero] at h2
      have h3 := h2.inv₀ (by norm_num)
      rw [inv_one] at h3
      refine h3.congr' ?_
      filter_upwards [hlam.eventually_gt_atTop 0] with x hx
      field_simp
    have h4 : Tendsto (fun x : ℝ => E₀ / Real.log x) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hlam
    have := (tendsto_const_nhds (x := A - δ₂)).mul h1 |>.sub h4
    simpa using this
  have hfin : Tendsto (fun x : ℝ => G1 x - (c₀ + δ) * G2 x) atTop
      (𝓝 (Λ σ - (c₀ + δ) * (A - δ₂))) := hG1lim.sub (hG2lim.const_mul _)
  have hneg : Λ σ - (c₀ + δ) * (A - δ₂) < 0 := by
    have e : (c₀ + δ) * δ₂ = δ * A / 4 := by rw [hδ₂]; field_simp
    nlinarith
  filter_upwards [hfin.eventually (gt_mem_nhds hneg), hlam.eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with x hx hlx hx1
  have hxpos : 0 < x := by linarith
  have hxl : 0 < x / Real.log x := by positivity
  have hid1 : (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * (1 + 1 / (x ^ β - 1)) *
        (((x + 1) * (A + σ) + x ^ (1 - σ) * (C₁ * Real.log x)) * T1 x + (x + 1) * Cd * T2 x) =
      G1 x * (x / Real.log x) := by
    have e : x ^ (1 - σ) = x / x ^ σ := by rw [Real.rpow_sub hxpos, Real.rpow_one]
    simp only [hG1]
    rw [e]
    have : x ^ σ ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
    field_simp
  have hid2 : x / (Real.log x + Real.log 2) * (A - δ₂) - E₀ * (x / Real.log x ^ 2) =
      G2 x * (x / Real.log x) := by
    simp only [hG2]
    have : Real.log x + Real.log 2 ≠ 0 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    field_simp
  rw [hid1, hid2]
  have : G1 x ≤ (c₀ + δ) * G2 x := by linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right this hxl.le

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_Rlim (A Cd C₁ E₀ η β δ : ℝ) (hA : 0 < A) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E₀)
    (hη : 0 < η) (hη2 : η < 1 / 2) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (hδ : 0 < δ) :
    ∃ σ δ₂ : ℝ, 0 < σ ∧ 3 * σ < 1 / 2 - η ∧ 0 < δ₂ ∧ δ₂ < A ∧ ∀ᶠ x : ℝ in atTop,
      (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * (1 + 1 / (x ^ β - 1)) *
        (((x + 1) * (A + σ) + x ^ (1 - σ) * (C₁ * Real.log x)) *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
          (x + 1) * Cd *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p)) ≤
      (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
        (x / (Real.log x + Real.log 2) * (A - δ₂) - E₀ * (x / Real.log x ^ 2)) :=
  p186cu_Rlim_aux A Cd C₁ E₀ η β δ hA hCd hC₁ hE hη hη2 hβ0 hβη hδ
