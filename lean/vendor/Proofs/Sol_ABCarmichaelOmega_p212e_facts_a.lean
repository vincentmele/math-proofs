/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_facts_a`, Prove2Me theorem cbebbc18-5f3d-5855-b65e-601bb80fed7d
  https://prove2.me/theorems/cbebbc18-5f3d-5855-b65e-601bb80fed7d
Submission cdd7823e-ad5f-4dc2-9185-cbf1fdeb8839 by vincentmele,
  submitted 2026-12-25 00:56 UTC, accepted 2026-12-25 00:57 UTC.
Statement by vincentmele, published 2026-12-25 00:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_facts_a`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

private theorem p212e_facts_a_ev_poly (β : ℝ) (hβ : 0 < β) (j C : ℝ) :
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

private theorem p212e_facts_a_log40500 : Real.log 40500 ≤ 12 := by
  have h1 : Real.log 40500 ≤ Real.log (2 ^ 16) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 16) = 16 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h2] at h1
  linarith

/-- the number `k(x)` is at most `98 + log x / 4` -/
private theorem p212e_facts_a_k_le (e₁ x : ℝ) (he₁ : 0 < e₁) (he₁8 : e₁ ≤ 1 / 32) (hl : 0 ≤ Real.log x) :
    ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ 98 + Real.log x / 4 := by
  have hnn : 0 ≤ 8 * (Real.log 40500 + e₁ * Real.log x) := by
    have h1 : 0 ≤ Real.log 40500 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ e₁ * Real.log x := mul_nonneg he₁.le hl
    linarith
  have h1 := Nat.ceil_lt_add_one hnn
  have h2 := p212e_facts_a_log40500
  have h3 : e₁ * Real.log x ≤ 1 / 32 * Real.log x := mul_le_mul_of_nonneg_right he₁8 hl
  push_cast
  linarith


private theorem p212e_facts_a_ev_polyN (β : ℝ) (hβ : 0 < β) (n : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ n ≤ x ^ β := by
  filter_upwards [p212e_facts_a_ev_poly β hβ (n : ℝ) C] with x hx
  rwa [Real.rpow_natCast] at hx

private theorem p212e_facts_a_exp_third : (0.71 : ℝ) ≤ Real.exp (-(1 / 3)) := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpos : 0 < Real.exp (1 / 3) := Real.exp_pos _
  have h4 : Real.exp (1 / 3) < 1.4 := by
    by_contra hcon
    push_neg at hcon
    have h5 : (1.4 : ℝ) ^ 3 ≤ Real.exp (1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hcon 3
    rw [h3] at h5
    norm_num at h5
    linarith
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  nlinarith

private theorem p212e_facts_a_log40500_ge : 10 ≤ Real.log 40500 := by
  have h1 : Real.log (2 ^ 15) ≤ Real.log 40500 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 15) = 15 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h2] at h1
  linarith

/-- the Bernoulli-type bound for the exceptional characters -/
private theorem p212e_facts_a_K (x e₁ : ℝ) (hx : 1 < x) (hl : 1 ≤ Real.log x) (he₁ : 0 < e₁) (N : ℝ)
    (hN : x ^ (1 - e₁) ≤ N) (kk : ℕ)
    (hk : 8 * (Real.log 40500 + e₁ * Real.log x) + 1 ≤ (kk : ℝ)) :
    60 * ((kk : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ kk ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ (1 - e₁) := Real.rpow_pos_of_pos hx0 _
  have hN0 : 0 < N := lt_of_lt_of_le hxe hN
  have hxe1 : 0 < x ^ e₁ := Real.rpow_pos_of_pos hx0 _
  have hxx : x = x ^ e₁ * x ^ (1 - e₁) := by
    rw [← Real.rpow_add hx0]; simp
  have hlam0 : 0 < Real.log x := by linarith
  set s : ℝ := Real.log 40500 + e₁ * Real.log x with hs
  have hs10 : 10 ≤ s := by
    have := p212e_facts_a_log40500_ge
    have : 0 ≤ e₁ * Real.log x := mul_nonneg he₁.le hlam0.le
    linarith
  have hkk0 : (0 : ℝ) ≤ kk := by positivity
  -- the fraction
  have hfrac : 135 * x / (N * Real.log x) ≤ 135 * x ^ e₁ := by
    rw [div_le_iff₀ (mul_pos hN0 hlam0)]
    have h1 : x ^ (1 - e₁) * 1 ≤ N * Real.log x :=
      mul_le_mul hN hl (by norm_num) hN0.le
    calc 135 * x = 135 * (x ^ e₁ * x ^ (1 - e₁)) := by rw [← hxx]
      _ ≤ 135 * (x ^ e₁ * (N * Real.log x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hxe1.le) (by norm_num)
      _ = 135 * x ^ e₁ * (N * Real.log x) := by ring
  have hP : (0.71 : ℝ) ^ kk ≤ Real.exp (-((kk : ℝ) / 3)) := by
    have : (0.71 : ℝ) ^ kk ≤ (Real.exp (-(1 / 3))) ^ kk :=
      pow_le_pow_left₀ (by norm_num) p212e_facts_a_exp_third kk
    rw [← Real.exp_nat_mul] at this
    calc (0.71 : ℝ) ^ kk ≤ Real.exp (kk * (-(1 / 3))) := this
      _ = Real.exp (-((kk : ℝ) / 3)) := by congr 1; ring
  have hk1 : (kk : ℝ) + 1 ≤ 6 * Real.exp ((kk : ℝ) / 6) := by
    have := Real.add_one_le_exp ((kk : ℝ) / 6)
    linarith
  have hQ : ((kk : ℝ) + 1) * (0.71 : ℝ) ^ kk ≤ 6 * Real.exp (-((kk : ℝ) / 6)) := by
    calc ((kk : ℝ) + 1) * (0.71 : ℝ) ^ kk
        ≤ (6 * Real.exp ((kk : ℝ) / 6)) * Real.exp (-((kk : ℝ) / 3)) :=
          mul_le_mul hk1 hP (by positivity) (by positivity)
      _ = 6 * Real.exp (-((kk : ℝ) / 6)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hE : Real.exp (-((kk : ℝ) / 6)) ≤ Real.exp (-s) * (1 / 2) := by
    have h1 : Real.exp (-((kk : ℝ) / 6)) ≤ Real.exp (-s + -(s / 3)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h1
    have h2 : Real.exp (-(s / 3)) ≤ 1 / 2 := by
      have h3 : Real.exp (-(s / 3)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h5 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      rw [h5] at h3
      have : 1 / Real.exp 1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h4
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hexps : Real.exp (-s) = 1 / (40500 * x ^ e₁) := by
    rw [hs, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hx0,
      mul_comm e₁ (Real.log x)]
    simp
  have hpow0 : 0 ≤ (0.71 : ℝ) ^ kk := by positivity
  calc 60 * ((kk : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ kk
      = 60 * (135 * x / (N * Real.log x)) * (((kk : ℝ) + 1) * (0.71 : ℝ) ^ kk) := by ring
    _ ≤ 60 * (135 * x ^ e₁) * (6 * (1 / (40500 * x ^ e₁) * (1 / 2))) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hfrac (by norm_num)
        · rw [← hexps]; linarith
        · positivity
        · positivity
    _ ≤ 1 := by
        have : 60 * (135 * x ^ e₁) * (6 * (1 / (40500 * x ^ e₁) * (1 / 2))) = 3 / 5 := by
          field_simp; norm_num
        rw [this]; norm_num

set_option maxHeartbeats 1000000 in
private theorem p212e_facts_a_main (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (α e₁ C X₀ CL : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he₁ : 0 < e₁) (he₁α : e₁ ≤ α / 4)
    (he₁8 : e₁ ≤ 1 / 32) (he₁h : α + e₁ < 1 / 2) (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
      18 * (Real.log x) ^ 3 * (w : ℝ) ≤ x ∧
      (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
        Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)) ≤ (CL + 1) * x ^ α) ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (w : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      (∀ N : ℝ, x ^ (1 - e₁) ≤ N →
        60 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1) ≤ 1) ∧
      4 ≤ x ^ α * Real.log x ∧
      2 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ α * Real.log x ∧
      36 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧
      4 * x ^ (1 - α) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - α) ≤ 0.09 * x ^ (1 - e₁) ∧
      Real.log (40 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16) := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hM1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hax := abs_nonneg (a : ℝ)
  have hβ : 0 < 1 / 2 - α - e₁ := by linarith
  have hβ3 : 0 < α - e₁ := by linarith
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
  have E8 := p212e_facts_a_ev_polyN 1 one_pos 3 (18 * (w : ℝ))
  have E9 : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ 2 ≤ x ^ α :=
    p212e_facts_a_ev_polyN α hα₀ 2 4
  have E9' : ∀ᶠ x : ℝ in atTop, 2 * Real.log M₀ ≤ x ^ α :=
    (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E10 := p212e_facts_a_ev_polyN (1 / 2 - α - e₁) hβ 2 (9 * 10 ^ 4 * C * w * (CL + 2))
  have E13 := p212e_facts_a_ev_poly (1 - e₁) (by linarith) 1 36
  have E15 := p212e_facts_a_ev_poly (α - e₁) hβ3 1 178
  filter_upwards [E1, E2, E3, E4, E5, E6, E8, E9, E9', E10, E13, E15] with x h1 h2 h3 h4 h5 h6 h8
    h9 h9' h10 h13 h15
  have hx0 : 0 < x := by linarith
  have hlam0 : 0 < Real.log x := by linarith
  have hlam60 : 60 ≤ Real.log x := by linarith
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hy3 : 643 ≤ x ^ α := by
    have : (0 : ℝ) ≤ (w : ℝ) + M₀ + c + |(a : ℝ)| := by linarith
    linarith
  have hk1 := p212e_facts_a_k_le e₁ x he₁ he₁8 hlam0.le
  have hk2 : 8 * (Real.log 40500 + e₁ * Real.log x) + 1 ≤
      ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (8 * (Real.log 40500 + e₁ * Real.log x))
    push_cast
    linarith
  have hK := fun (N : ℝ) (hN : x ^ (1 - e₁) ≤ N) =>
    p212e_facts_a_K x e₁ (by linarith) (by linarith) he₁ N hN _ hk2
  generalize ⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 = kk at hk1 hk2 hK ⊢
  have hkL : (kk : ℝ) ≤ Real.log x := by linarith
  have hk0 : (0 : ℝ) ≤ kk := by positivity
  have hx1e : x ^ (1 - e₁) = x ^ (1 - α) * x ^ (α - e₁) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa0 : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx0 _
  have h15' : 178 * Real.log x ≤ x ^ (α - e₁) := by simpa using h15
  refine ⟨h1, h2, hlam60, by linarith, h5, h6, hkL, ?_, ?_, ?_, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 18 λ³ w ≤ x
    have h8' : 18 * (w : ℝ) * (Real.log x) ^ 3 ≤ x := by simpa using h8
    calc 18 * (Real.log x) ^ 3 * (w : ℝ) = 18 * (w : ℝ) * (Real.log x) ^ 3 := by ring
      _ ≤ x := h8'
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
  · -- 2k ≤ y λ
    have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ x ^ α by linarith) hlam0.le
    linarith
  · -- 36 k ≤ x^(1-e₁)
    have h13' : 36 * Real.log x ≤ x ^ (1 - e₁) := by simpa using h13
    exact le_trans (mul_le_mul_of_nonneg_left hkL (by norm_num)) h13'
  · -- 4 x^(1-α) ≤ x^(1-e₁)/2
    rw [hx1e]
    have h4v : 4 ≤ x ^ (α - e₁) / 2 := by linarith only [h15', hlam60]
    calc 4 * x ^ (1 - α) = x ^ (1 - α) * 4 := by ring
      _ ≤ x ^ (1 - α) * (x ^ (α - e₁) / 2) := mul_le_mul_of_nonneg_left h4v hxa0.le
      _ = x ^ (1 - α) * x ^ (α - e₁) / 2 := by ring
  · -- 16 k x^(1-α) ≤ 0.09 x^(1-e₁)
    rw [hx1e]
    have h5v : 16 * (kk : ℝ) ≤ 0.09 * x ^ (α - e₁) := by linarith only [h15', hkL, hlam0]
    calc 16 * (kk : ℝ) * x ^ (1 - α) ≤ (0.09 * x ^ (α - e₁)) * x ^ (1 - α) :=
          mul_le_mul_of_nonneg_right h5v hxa0.le
      _ = 0.09 * (x ^ (1 - α) * x ^ (α - e₁)) := by ring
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

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_facts_a (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (α e₁ C X₀ CL : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he₁ : 0 < e₁) (he₁α : e₁ ≤ α / 4)
    (he₁8 : e₁ ≤ 1 / 32) (he₁h : α + e₁ < 1 / 2) (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
      18 * (Real.log x) ^ 3 * (w : ℝ) ≤ x ∧
      (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
        Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)) ≤ (CL + 1) * x ^ α) ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (w : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      (∀ N : ℝ, x ^ (1 - e₁) ≤ N →
        60 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1) ≤ 1) ∧
      4 ≤ x ^ α * Real.log x ∧
      2 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ α * Real.log x ∧
      36 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧
      4 * x ^ (1 - α) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - α) ≤ 0.09 * x ^ (1 - e₁) ∧
      Real.log (40 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16) :=
  p212e_facts_a_main c hc a w M₀ hw hM₀ α e₁ C X₀ CL hα₀ hα₁ he₁ he₁α he₁8 he₁h hCL hC
