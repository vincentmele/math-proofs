/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217e_facts`, Prove2Me theorem c7722abf-e10c-589d-90a0-9dfce8719f2e
  https://prove2.me/theorems/c7722abf-e10c-589d-90a0-9dfce8719f2e
Submission 4ec26515-7b5f-4f37-aa13-7f47a04b3df4 by vincentmele,
  submitted 2026-12-25 04:42 UTC, accepted 2026-12-25 04:43 UTC.
Statement by vincentmele, published 2026-12-25 04:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217e_facts`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

private theorem p217e_facts_ev_poly (β : ℝ) (hβ : 0 < β) (j C : ℝ) :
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

private theorem p217e_facts_ev_polyN (β : ℝ) (hβ : 0 < β) (n : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ n ≤ x ^ β := by
  filter_upwards [p217e_facts_ev_poly β hβ (n : ℝ) C] with x hx
  rwa [Real.rpow_natCast] at hx

private theorem p217e_facts_main (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (α e₁ C X₀ CL : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he₁ : 0 < e₁) (he₁h : α + e₁ < 1 / 2)
    (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      18 * (Real.log x) ^ 3 * (w : ℝ) ≤ x ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (w : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      4 ≤ x ^ α * Real.log x ∧
      ∀ k : ℕ, (k : ℝ) ≤ Real.log x →
        (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
          Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ k) ≤ (CL + 1) * x ^ α) ∧
        2 * (k : ℝ) ≤ x ^ α * Real.log x ∧
        Real.log (40 * ((k : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16) := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hM1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hax := abs_nonneg (a : ℝ)
  have hβ : 0 < 1 / 2 - α - e₁ := by linarith
  have E1 : ∀ᶠ x : ℝ in atTop, X₀ ≤ x := eventually_ge_atTop _
  have E2 : ∀ᶠ x : ℝ in atTop, 3 ≤ x := eventually_ge_atTop _
  have E3 : ∀ᶠ x : ℝ in atTop, 600 + 32 * (CL + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E4 : ∀ᶠ x : ℝ in atTop, (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 + 640 ≤ x ^ α :=
    (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E5 : ∀ᶠ x : ℝ in atTop, (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x := by
    filter_upwards [eventually_ge_atTop (((c : ℝ) + |(a : ℝ)| + 1) ^ 2)] with x hx
    exact (Real.le_sqrt' (by positivity)).2 hx
  have E6 : ∀ᶠ x : ℝ in atTop, 4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x := eventually_ge_atTop _
  have E8 := p217e_facts_ev_polyN 1 one_pos 3 (18 * (w : ℝ))
  have E9 : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ 2 ≤ x ^ α :=
    p217e_facts_ev_polyN α hα₀ 2 4
  have E9' : ∀ᶠ x : ℝ in atTop, 2 * Real.log M₀ ≤ x ^ α :=
    (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E10 := p217e_facts_ev_polyN (1 / 2 - α - e₁) hβ 2 (9 * 10 ^ 4 * C * w * (CL + 2))
  filter_upwards [E1, E2, E3, E4, E5, E6, E8, E9, E9', E10] with x h1 h2 h3 h4 h5 h6 h8
    h9 h9' h10
  have hx0 : 0 < x := by linarith
  have hlam0 : 0 < Real.log x := by linarith
  have hlam60 : 60 ≤ Real.log x := by linarith
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hy3 : 643 ≤ x ^ α := by
    have : (0 : ℝ) ≤ (w : ℝ) + M₀ + c + |(a : ℝ)| := by linarith
    linarith
  refine ⟨h1, h2, hlam60, by linarith, h5, h6, ?_, ?_, ?_, ?_⟩
  · -- 18 λ³ w ≤ x
    have h8' : 18 * (w : ℝ) * (Real.log x) ^ 3 ≤ x := by simpa using h8
    calc 18 * (Real.log x) ^ 3 * (w : ℝ) = 18 * (w : ℝ) * (Real.log x) ^ 3 := by ring
      _ ≤ x := h8'
  · -- (4.1)
    intro N hN D hD0 hD
    have hφ : (Nat.totient w : ℝ) ≤ w := by exact_mod_cast Nat.totient_le w
    have hwlog : Real.log (w : ℝ) ≤ w := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w by linarith)
      linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hwne : (w : ℝ) ≠ 0 := by linarith
    have h3D : Real.log (3 * D * w) ≤ (CL + 2) * x ^ α := by
      rw [Real.log_mul (mul_ne_zero (by norm_num) hD0.ne') hwne,
        Real.log_mul (by norm_num) hD0.ne']
      have : (w : ℝ) + 3 ≤ x ^ α := by linarith
      linarith
    have hA : 0 ≤ 10 ^ 4 * C * (Nat.totient w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2) := by
      positivity
    have hsq : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hxN : x ^ (1 - e₁) = Real.sqrt x * x ^ α * x ^ (1 / 2 - α - e₁) := by
      rw [hsq, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1; ring
    have hsy : 0 < Real.sqrt x * x ^ α := mul_pos (Real.sqrt_pos.2 hx0) hy0
    calc 10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * w))
        = (10 ^ 4 * C * (Nat.totient w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2)) *
            Real.log (3 * D * w) := by ring
      _ ≤ (10 ^ 4 * C * (Nat.totient w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2)) *
            ((CL + 2) * x ^ α) := mul_le_mul_of_nonneg_left h3D hA
      _ ≤ (10 ^ 4 * C * (w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2)) *
            ((CL + 2) * x ^ α) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = (10 ^ 4 * C * (w : ℝ) * (CL + 2) * (Real.log x) ^ 2) * (Real.sqrt x * x ^ α) := by
          ring
      _ ≤ (1 / 9 * x ^ (1 / 2 - α - e₁)) * (Real.sqrt x * x ^ α) :=
          mul_le_mul_of_nonneg_right (by linarith) hsy.le
      _ = (1 / 3 : ℝ) ^ 2 * x ^ (1 - e₁) := by rw [hxN]; ring
      _ ≤ (1 / 3 : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_left hN (by norm_num)
  · -- 4 ≤ y λ
    calc (4 : ℝ) ≤ 3 * 60 := by norm_num
      _ ≤ x ^ α * Real.log x := mul_le_mul (by linarith) hlam60 (by norm_num) hy0.le
  · intro kk hkL
    have hk0 : (0 : ℝ) ≤ kk := by positivity
    refine ⟨?_, ?_, ?_⟩
    · -- lcm
      intro L hL1 hL
      have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      have hY1 : (1 : ℝ) ≤ (c : ℝ) * x + |(a : ℝ)| := by
        have : (1 : ℝ) * 3 ≤ c * x := mul_le_mul hc1 h2 (by norm_num) (by linarith)
        linarith
      have hY0 : 0 < (c : ℝ) * x + |(a : ℝ)| := by linarith
      have hYx : (c : ℝ) * x + |(a : ℝ)| ≤ x ^ 2 := by
        have e1 := mul_le_mul_of_nonneg_left h6 hx0.le
        have e2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ x by linarith) hax
        first | linarith | nlinarith
      have hlogY : Real.log ((c : ℝ) * x + |(a : ℝ)|) ≤ 2 * Real.log x := by
        calc _ ≤ Real.log (x ^ 2) := Real.log_le_log hY0 hYx
          _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      have hlogY0 : 0 ≤ Real.log ((c : ℝ) * x + |(a : ℝ)|) := Real.log_nonneg hY1
      have hM0ne : (M₀ : ℝ) ≠ 0 := by linarith
      have hLne : (L : ℝ) ≠ 0 := by linarith
      have hYk : ((c : ℝ) * x + |(a : ℝ)|) ^ kk ≠ 0 := (pow_pos hY0 _).ne'
      rw [Real.log_mul (mul_ne_zero hM0ne hLne) hYk, Real.log_mul hM0ne hLne, Real.log_pow]
      have hM0 : Real.log M₀ ≤ x ^ α / 2 := by linarith
      have hkY : (kk : ℝ) * Real.log ((c : ℝ) * x + |(a : ℝ)|) ≤ x ^ α / 2 := by
        calc _ ≤ Real.log x * (2 * Real.log x) :=
              mul_le_mul hkL hlogY hlogY0 hlam0.le
          _ = 2 * (Real.log x) ^ 2 := by ring
          _ ≤ x ^ α / 2 := by linarith
      linarith
    · -- 2k ≤ y λ
      have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ x ^ α by linarith) hlam0.le
      linarith
    · -- last
      have hlg : Real.log (40 * ((kk : ℝ) + 1)) ≤ 40 * ((kk : ℝ) + 1) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 40 * ((kk : ℝ) + 1) by positivity)
        linarith
      have hy640 : 640 ≤ x ^ α := by linarith
      have hCLy : 0 ≤ CL + 1 := by linarith
      -- y λ / 32 ≥ (CL+1) y and ≥ 20 λ
      have p1 : (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 32 := by
        have := mul_le_mul_of_nonneg_left (show 32 * (CL + 1) ≤ Real.log x by linarith) hy0.le
        nlinarith
      have p2 : 20 * Real.log x ≤ x ^ α * Real.log x / 32 := by
        have := mul_le_mul_of_nonneg_right hy640 hlam0.le
        nlinarith
      nlinarith
end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217e_facts (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (α e₁ C X₀ CL : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he₁ : 0 < e₁) (he₁h : α + e₁ < 1 / 2)
    (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      18 * (Real.log x) ^ 3 * (w : ℝ) ≤ x ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (w : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      4 ≤ x ^ α * Real.log x ∧
      ∀ k : ℕ, (k : ℝ) ≤ Real.log x →
        (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
          Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ k) ≤ (CL + 1) * x ^ α) ∧
        2 * (k : ℝ) ≤ x ^ α * Real.log x ∧
        Real.log (40 * ((k : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16) :=
  p217e_facts_main c hc a w M₀ hw hM₀ α e₁ C X₀ CL hα₀ hα₁ he₁ he₁h hCL hC
