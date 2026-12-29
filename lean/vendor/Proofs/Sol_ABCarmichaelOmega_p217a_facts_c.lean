/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217a_facts_c`, Prove2Me theorem 6da86d22-3fa5-5af0-9a67-7707ec36ad58
  https://prove2.me/theorems/6da86d22-3fa5-5af0-9a67-7707ec36ad58
Submission 606b06e6-cb8b-41ff-a18e-bd417c3c26f0 by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC.
Statement by vincentmele, published 2026-12-25 04:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217a_facts_c`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

private theorem p217a_facts_c_ev_poly (β : ℝ) (hβ : 0 < β) (j C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ j ≤ x ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop j hβ).bound
    (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  have h1 : C * Real.log x ^ j ≤ |C| * Real.log x ^ j :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hl.le _)
  have h2 : |C| * Real.log x ^ j ≤ |C| * (1 / (|C| + 1) * x ^ β) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg C)
  have hxb : 0 ≤ x ^ β := Real.rpow_nonneg (by linarith) _
  have h3 : |C| * (1 / (|C| + 1) * x ^ β) ≤ x ^ β := by
    have h4 : |C| / (|C| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |C| * (1 / (|C| + 1) * x ^ β) = (|C| / (|C| + 1)) * x ^ β := by ring
      _ ≤ 1 * x ^ β := mul_le_mul_of_nonneg_right h4 hxb
      _ = x ^ β := one_mul _
  linarith

private theorem p217a_facts_c_log40500 : Real.log 40500 ≤ 12 := by
  have h1 : Real.log 40500 ≤ Real.log (2 ^ 16) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 16) = 16 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h2] at h1
  linarith

/-- the number `k(x)` is at most `98 + log x / 4` -/
private theorem p217a_facts_c_k_le (e₁ x : ℝ) (he₁ : 0 < e₁) (he₁8 : e₁ ≤ 1 / 32) (hl : 0 ≤ Real.log x) :
    ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ 98 + Real.log x / 4 := by
  have hnn : 0 ≤ 8 * (Real.log 40500 + e₁ * Real.log x) := by
    have h1 : 0 ≤ Real.log 40500 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ e₁ * Real.log x := mul_nonneg he₁.le hl
    linarith
  have h1 := Nat.ceil_lt_add_one hnn
  have h2 := p217a_facts_c_log40500
  have h3 : e₁ * Real.log x ≤ 1 / 32 * Real.log x := mul_le_mul_of_nonneg_right he₁8 hl
  push_cast
  linarith


private theorem p217a_facts_c_main (η e₁ : ℝ) (he₁ : 0 < e₁) (he₁η : e₁ ≤ η / 2) (he₁8 : e₁ ≤ 1 / 32) :
    ∀ᶠ x : ℝ in atTop,
      (4 * x ^ (1 - η) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - η) ≤
        0.09 * x ^ (1 - e₁)) := by
  have hβ3 : 0 < η - e₁ := by linarith
  have E3 : ∀ᶠ x : ℝ in atTop, 600 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  have E15 := p217a_facts_c_ev_poly (η - e₁) hβ3 1 178
  filter_upwards [E3, E15, eventually_gt_atTop (1 : ℝ)] with x h3 h15 hx1
  have hx0 : 0 < x := by linarith
  have hlam0 : 0 < Real.log x := by linarith
  have hk1 := p217a_facts_c_k_le e₁ x he₁ he₁8 hlam0.le
  generalize ⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 = kk at hk1 ⊢
  have hkL : (kk : ℝ) ≤ Real.log x := by linarith
  have hk0 : (0 : ℝ) ≤ kk := by positivity
  have hx1e : x ^ (1 - e₁) = x ^ (1 - η) * x ^ (η - e₁) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa0 : 0 < x ^ (1 - η) := Real.rpow_pos_of_pos hx0 _
  have h15' : 178 * Real.log x ≤ x ^ (η - e₁) := by simpa using h15
  refine ⟨?_, ?_⟩
  · rw [hx1e]
    have h4v : 4 ≤ x ^ (η - e₁) / 2 := by linarith only [h15', h3]
    calc 4 * x ^ (1 - η) = x ^ (1 - η) * 4 := by ring
      _ ≤ x ^ (1 - η) * (x ^ (η - e₁) / 2) := mul_le_mul_of_nonneg_left h4v hxa0.le
      _ = x ^ (1 - η) * x ^ (η - e₁) / 2 := by ring
  · rw [hx1e]
    have h5v : 16 * (kk : ℝ) ≤ 0.09 * x ^ (η - e₁) := by linarith only [h15', hkL, hlam0]
    calc 16 * (kk : ℝ) * x ^ (1 - η) ≤ (0.09 * x ^ (η - e₁)) * x ^ (1 - η) :=
          mul_le_mul_of_nonneg_right h5v hxa0.le
      _ = 0.09 * (x ^ (1 - η) * x ^ (η - e₁)) := by ring

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217a_facts_c (η e₁ : ℝ) (he₁ : 0 < e₁) (he₁η : e₁ ≤ η / 2) (he₁8 : e₁ ≤ 1 / 32) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (4 * x ^ (1 - η) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - η) ≤
        0.09 * x ^ (1 - e₁)) :=
  p217a_facts_c_main η e₁ he₁ he₁η he₁8
