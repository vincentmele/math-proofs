/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_4_11_scales`, Prove2Me theorem 10842019-33f0-5f7b-9a82-8966ab2879a4
  https://prove2.me/theorems/10842019-33f0-5f7b-9a82-8966ab2879a4
Submission 2baa2a0c-6201-4d5c-b736-123a93936966 by vincentmele,
  submitted 2026-12-29 19:05 UTC, accepted 2026-12-29 19:06 UTC.
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_11_scales`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P257E3

/-- The exponent comparison: if `1 < s ≤ X` and `log X ≤ (1 + η) log s`, then `X^(c-ε) ≤ s^(c-ε/2)`
for `η = ε / (2 (|c| + ε + 1))`. -/
private theorem rpow_compare (c ε : ℝ) (hε : 0 < ε) (X s : ℝ) (hs : 1 < s) (hsX : s ≤ X)
    (hlog : Real.log X ≤ (1 + ε / (2 * (|c| + ε + 1))) * Real.log s) :
    X ^ (c - ε) ≤ s ^ (c - ε / 2) := by
  set η := ε / (2 * (|c| + ε + 1)) with hηdef
  have hK : 0 < |c| + ε + 1 := by positivity
  have hη : 0 ≤ η := by positivity
  have hηK : η * (|c| + ε + 1) = ε / 2 := by rw [hηdef]; field_simp
  have hX0 : 0 < X := by linarith
  have hs0 : 0 < s := by linarith
  have hℓ : 0 < Real.log s := Real.log_pos hs
  have hℓL : Real.log s ≤ Real.log X := Real.log_le_log hs0 hsX
  rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hs0, mul_comm (Real.log X), mul_comm (Real.log s)]
  apply Real.exp_le_exp.2
  set L := Real.log X
  set ℓ := Real.log s
  have hec : c - ε ≤ |c| := by linarith [le_abs_self c]
  by_cases ha : 0 ≤ c - ε / 2
  · by_cases he : c - ε ≤ 0
    · nlinarith
    · push Not at he
      have h1 : (1 + η) * (c - ε) ≤ c - ε / 2 := by nlinarith
      calc (c - ε) * L ≤ (c - ε) * ((1 + η) * ℓ) := mul_le_mul_of_nonneg_left hlog he.le
        _ = ((1 + η) * (c - ε)) * ℓ := by ring
        _ ≤ (c - ε / 2) * ℓ := mul_le_mul_of_nonneg_right h1 hℓ.le
  · push Not at ha
    nlinarith

open Filter in
private theorem scales (c : ℝ) (hc : 0 < c) (S : Set ℝ) (cnt : ℝ → ℝ) (hmono : Monotone cnt)
    (hdense : ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ∃ s ∈ S, 1 < s ∧ s ≤ X ∧ Real.log X ≤ (1 + η) * Real.log s)
    (hcount : ∀ ε : ℝ, 0 < ε → ∃ s₁ : ℝ, ∀ s ∈ S, s₁ ≤ s → s ^ (c - ε) < cnt s) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (c - ε) < cnt X := by
  intro ε hε
  have hK : 0 < |c| + ε + 1 := by positivity
  set η := ε / (2 * (|c| + ε + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨X₁, hX₁⟩ := hdense η hη
  obtain ⟨s₁, hs₁⟩ := hcount (ε / 2) (by positivity)
  set m := max s₁ 1 with hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max X₁ (m ^ (1 + η)), fun X hX => ?_⟩
  have hXa : X₁ ≤ X := (le_max_left _ _).trans hX
  have hXb : m ^ (1 + η) ≤ X := (le_max_right _ _).trans hX
  obtain ⟨s, hsS, hs1, hsX, hlog⟩ := hX₁ X hXa
  -- s ≥ m ≥ s₁
  have hX0 : 0 < X := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : (1 + η) * Real.log m ≤ Real.log X := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hm0 _) hXb
    rw [Real.log_rpow hm0] at this
    linarith
  have h2 : Real.log m ≤ Real.log s := by
    have h3 : (1 + η) * Real.log m ≤ (1 + η) * Real.log s := h1.trans hlog
    exact le_of_mul_le_mul_left h3 (by linarith)
  have h4 : m ≤ s := (Real.log_le_log_iff hm0 hs0).1 h2
  have h5 : s₁ ≤ s := (le_max_left _ _).trans h4
  have h6 : s ^ (c - ε / 2) < cnt s := hs₁ s hsS h5
  calc X ^ (c - ε) ≤ s ^ (c - ε / 2) := rpow_compare c ε hε X s hs1 hsX hlog
    _ < cnt s := h6
    _ ≤ cnt X := hmono hsX

end P257E3

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_11_scales (c : ℝ) (hc : 0 < c) (S : Set ℝ) (cnt : ℝ → ℝ) (hmono : Monotone cnt)
    (hdense : ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ∃ s ∈ S, 1 < s ∧ s ≤ X ∧ Real.log X ≤ (1 + η) * Real.log s)
    (hcount : ∀ ε : ℝ, 0 < ε → ∃ s₁ : ℝ, ∀ s ∈ S, s₁ ≤ s → s ^ (c - ε) < cnt s) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (c - ε) < cnt X :=
  P257E3.scales c hc S cnt hmono hdense hcount
