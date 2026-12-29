/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217b_scale`, Prove2Me theorem 7a92383c-70b5-597c-8592-a790f9359890
  https://prove2.me/theorems/7a92383c-70b5-597c-8592-a790f9359890
Submission 2e68df53-a617-4e0e-b433-a4af5374d28b by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:39 UTC.
Statement by vincentmele, published 2026-12-25 04:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217b_scale`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace ABCarmichaelOmega

private theorem p217b_scale_main (α η' η x₀ : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (hη'₀ : 0 < η') (hη'η : η' ≤ η)
    (hη₁ : η < 1) (hη'α : η' ≤ (1 - α) / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      x₀ ≤ (k : ℝ) ^ (1 / (1 - η')) ∧
      ((k : ℝ) ^ (1 / (1 - η'))) ^ α * Real.log ((k : ℝ) ^ (1 / (1 - η'))) ≤ k ∧
      (k : ℝ) ≤ ((k : ℝ) ^ (1 / (1 - η'))) ^ (1 - η') ∧
      ((k : ℝ) ^ (1 / (1 - η'))) ^ k ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) := by
  have h1η' : 0 < 1 - η' := by linarith
  have h1η : 0 < 1 - η := by linarith
  set s : ℝ := 1 / (1 - η') with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ h1η']; linarith
  have hspos : 0 < s := by linarith
  have hsη : s ≤ 1 / (1 - η) := one_div_le_one_div_of_le h1η (by linarith)
  have hsα : s * α = α / (1 - η') := by rw [hs]; field_simp
  have hsα1 : s * α < 1 := by rw [hsα, div_lt_one h1η']; linarith
  have hγ : 0 < 1 - s * α := by linarith
  have hev := (isLittleO_log_rpow_atTop hγ).def (c := 1 / s) (by positivity)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  refine ⟨⌈max K (max x₀ 1)⌉₊, fun k hk => ?_⟩
  have hky : max K (max x₀ 1) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hKk : K ≤ (k : ℝ) := le_trans (le_max_left _ _) hky
  have hx₀k : x₀ ≤ (k : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hky
  have h1k : 1 ≤ (k : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hky
  have hkpos : 0 < (k : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hx₀k.trans (Real.self_le_rpow_of_one_le h1k hs1)
  · have hl := hK k hKk
    rw [Real.norm_of_nonneg (Real.log_nonneg h1k), Real.norm_of_nonneg (Real.rpow_nonneg hkpos.le _)] at hl
    rw [← Real.rpow_mul hkpos.le, Real.log_rpow hkpos]
    have h2 : s * Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 - s * α) := by
      have := mul_le_mul_of_nonneg_left hl hspos.le
      rwa [← mul_assoc, mul_one_div_cancel hspos.ne', one_mul] at this
    calc (k : ℝ) ^ (s * α) * (s * Real.log (k : ℝ))
        ≤ (k : ℝ) ^ (s * α) * (k : ℝ) ^ (1 - s * α) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hkpos.le _)
      _ = k := by rw [← Real.rpow_add hkpos]; simp
  · rw [← Real.rpow_mul hkpos.le]
    have : s * (1 - η') = 1 := by rw [hs]; field_simp
    rw [this, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    apply Real.rpow_le_rpow_of_exponent_le h1k
    calc s * (k : ℝ) ≤ 1 / (1 - η) * k :=
          mul_le_mul_of_nonneg_right hsη (Nat.cast_nonneg k)
      _ = (k : ℝ) / (1 - η) := by ring

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217b_scale (α η' η x₀ : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (hη'₀ : 0 < η') (hη'η : η' ≤ η)
    (hη₁ : η < 1) (hη'α : η' ≤ (1 - α) / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      x₀ ≤ (k : ℝ) ^ (1 / (1 - η')) ∧
      ((k : ℝ) ^ (1 / (1 - η'))) ^ α * Real.log ((k : ℝ) ^ (1 / (1 - η'))) ≤ k ∧
      (k : ℝ) ≤ ((k : ℝ) ^ (1 / (1 - η'))) ^ (1 - η') ∧
      ((k : ℝ) ^ (1 / (1 - η'))) ^ k ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) :=
  ABCarmichaelOmega.p217b_scale_main α η' η x₀ hα₀ hα₁ hη'₀ hη'η hη₁ hη'α
