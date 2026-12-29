/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_facts_b`, Prove2Me theorem 26fedf65-6ea4-55bd-b535-06cc996ab67b
  https://prove2.me/theorems/26fedf65-6ea4-55bd-b535-06cc996ab67b
Submission 4de704ca-4d1f-4708-a166-e7c9940c6efb by vincentmele,
  submitted 2026-12-25 00:57 UTC, accepted 2026-12-25 00:58 UTC.
Statement by vincentmele, published 2026-12-25 00:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_facts_b`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

private theorem p212e_facts_b_ev_poly (β : ℝ) (hβ : 0 < β) (j C : ℝ) :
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

private theorem p212e_facts_b_log40500 : Real.log 40500 ≤ 12 := by
  have h1 : Real.log 40500 ≤ Real.log (2 ^ 16) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 16) = 16 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h2] at h1
  linarith

/-- the number `k(x)` is at most `98 + log x / 4` -/
private theorem p212e_facts_b_k_le (e₁ x : ℝ) (he₁ : 0 < e₁) (he₁8 : e₁ ≤ 1 / 32) (hl : 0 ≤ Real.log x) :
    ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ 98 + Real.log x / 4 := by
  have hnn : 0 ≤ 8 * (Real.log 40500 + e₁ * Real.log x) := by
    have h1 : 0 ≤ Real.log 40500 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ e₁ * Real.log x := mul_nonneg he₁.le hl
    linarith
  have h1 := Nat.ceil_lt_add_one hnn
  have h2 := p212e_facts_b_log40500
  have h3 : e₁ * Real.log x ≤ 1 / 32 * Real.log x := mul_le_mul_of_nonneg_right he₁8 hl
  push_cast
  linarith

private theorem p212e_facts_b_main (α ε e₁ CL : ℝ) (hα₀ : 0 < α) (hε : 0 < ε) (he₁ : 0 < e₁)
    (he₁ε : e₁ ≤ ε * α / 4) (he₁8 : e₁ ≤ 1 / 32) (hCL : 0 ≤ CL) :
    ∀ᶠ x : ℝ in Filter.atTop, (1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (α * Real.log x) +
        (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε ∧
      Real.log (10 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α ∧
      1 < x ^ α ∧ 1 < x) := by
  have hε4 : 0 < ε / 4 := by positivity
  have E1 : ∀ᶠ x : ℝ in atTop, 4 / ε ≤ x ^ α := (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E2 : ∀ᶠ x : ℝ in atTop, 4 / (α * ε) + 4 * (CL + 2) / (α * ε) + 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E3 : ∀ᶠ x : ℝ in atTop, 3 * (Real.log x) ^ ((1 : ℝ)) ≤ x ^ α / 2 := by
    filter_upwards [p212e_facts_b_ev_poly α hα₀ 1 6] with x hx
    linarith
  have E4 : ∀ᶠ x : ℝ in atTop, 1980 ≤ x ^ α := (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E5 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ α := (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E6 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop _
  filter_upwards [E1, E2, E3, E4, E5, E6] with x h1 h2 h3 h4 h5 h6
  rw [Real.rpow_one] at h3
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hlam1 : 1 ≤ Real.log x := by
    have : 0 ≤ 4 / (α * ε) + 4 * (CL + 2) / (α * ε) := by positivity
    linarith
  have hlam0 : 0 < Real.log x := by linarith
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · -- first inequality
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have t1 : 1 / x ^ α ≤ ε / 4 := by
      rw [div_le_iff₀ hy0]
      have : 4 / ε ≤ x ^ α := h1
      rw [div_le_iff₀ hε] at this
      nlinarith
    have t2 : (Real.log 2 + e₁ * Real.log x) / (α * Real.log x) ≤ ε / 4 + ε / 4 := by
      have hαl : 0 < α * Real.log x := mul_pos hα₀ hlam0
      have e2 : (Real.log 2 + e₁ * Real.log x) / (α * Real.log x)
          = Real.log 2 / (α * Real.log x) + e₁ / α := by
        field_simp
      rw [e2]
      have a1 : e₁ / α ≤ ε / 4 := by
        rw [div_le_iff₀ hα₀]; nlinarith
      have a2 : Real.log 2 / (α * Real.log x) ≤ ε / 4 := by
        rw [div_le_iff₀ hαl]
        have : 4 / (α * ε) ≤ Real.log x := by
          have : 0 ≤ 4 * (CL + 2) / (α * ε) := by positivity
          linarith
        rw [div_le_iff₀ (mul_pos hα₀ hε)] at this
        nlinarith
      linarith
    have t3 : (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε / 4 := by
      have hαl : 0 < α * (Real.log x) ^ 2 := by positivity
      rw [div_le_iff₀ hαl]
      have : 4 * (CL + 2) / (α * ε) ≤ Real.log x := by
        have : 0 ≤ 4 / (α * ε) := by positivity
        linarith
      rw [div_le_iff₀ (mul_pos hα₀ hε)] at this
      have h4 : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
      have h5 : ε * (α * Real.log x) ≤ ε * (α * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hα₀.le) hε.le
      nlinarith
    linarith
  · -- second inequality
    have hk := p212e_facts_b_k_le e₁ x he₁ he₁8 hlam0.le
    set K : ℝ := ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) with hK
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hlg : Real.log (10 * (K + 1)) ≤ 10 * (K + 1) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 10 * (K + 1) by positivity)
      linarith
    linarith
end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_facts_b (α ε e₁ CL : ℝ) (hα₀ : 0 < α) (hε : 0 < ε) (he₁ : 0 < e₁)
    (he₁ε : e₁ ≤ ε * α / 4) (he₁8 : e₁ ≤ 1 / 32) (hCL : 0 ≤ CL) :
    ∀ᶠ x : ℝ in Filter.atTop, (1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (α * Real.log x) +
        (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε ∧
      Real.log (10 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α ∧
      1 < x ^ α ∧ 1 < x) :=
  p212e_facts_b_main α ε e₁ CL hα₀ hε he₁ he₁ε he₁8 hCL
