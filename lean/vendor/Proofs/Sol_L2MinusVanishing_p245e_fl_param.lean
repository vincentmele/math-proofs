/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_param`, Prove2Me theorem 0b8a03c5-4d71-5315-98e9-572e31cbef23
  https://prove2.me/theorems/0b8a03c5-4d71-5315-98e9-572e31cbef23
Submission 369d2590-7c76-41eb-8664-0c9bf63e7b42 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 02:00 UTC.
Statement by vincentmele, published 2026-12-27 01:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_param`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

/-!
# The choice of the block parameters (child `p245e_fl_param`)

With `t = log u`, take `k = ⌈log₂ t⌉ + 2` (so `2^k ≥ 4t`, `G = k c₁ ≤ 5 c₁ log t`) and `m = 2⌈m'/2⌉` with
`m' = αu(1 - 2/t)`. Then the sieve level `m(1 + 4/2^k)` is at most `αu - αu/(2t)`, `r = eG/m ≤ 1/2`, and
`log(e · 4 e^{A₁G} r^m) ≤ 1 + log 4 + A₁ G + m'(1 + log G - log m')
  ≤ -αu(log u - log log 3u - log(κ/α) - 2)` once `log t` is large (the `s log log s` slack of the target absorbs
`m' log(eG) = O(m' log log log u)`) and `αu ≥ (3 + 60 c₁ A₁) log u`.
-/

namespace P245eParam

private lemma log_le_half (s : ℝ) (hs : 0 < s) : Real.log s ≤ s / 2 := by
  have h1 : Real.log (s / 2) ≤ s / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log s = Real.log 2 + Real.log (s / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h3 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  linarith


private lemma level_ineq (U t m' c₁ A₁ : ℝ) (m k : ℕ) (ht0 : 0 < t) (ht4 : 7 ≤ t) (hU0 : 0 < U)
    (hm' : m' = U * (1 - 2 / t)) (hmlt : (m : ℝ) < m' + 2) (h2k : 4 * t ≤ (2 : ℝ) ^ k)
    (hUt : (3 + 60 * c₁ * A₁) * t ≤ U) (hc₁ : 1 ≤ c₁) (hA₁ : 1 ≤ A₁) :
    (m : ℝ) * (1 + 4 / 2 ^ k) ≤ U - U / (2 * t) := by
  have htne : t ≠ 0 := ht0.ne'
  have h4k : 4 / (2 : ℝ) ^ k ≤ 1 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]; linarith
  have h1 : (m : ℝ) * (1 + 4 / 2 ^ k) ≤ (m' + 2) * (1 + 1 / t) := by
    apply mul_le_mul hmlt.le (by linarith) (by positivity) (by linarith)
  have e : (m' + 2) * (1 + 1 / t) = U - U / t - 2 * (U / t) * (1 / t) + 2 + 2 / t := by
    rw [hm']; field_simp; ring
  have h2 : 0 ≤ 2 * (U / t) * (1 / t) := by positivity
  have h3 : 4 ≤ U / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    have h6 : (5 : ℝ) ≤ 60 * c₁ * A₁ := by nlinarith
    have := mul_le_mul_of_nonneg_right h6 ht0.le
    linarith
  have h4 : U / t = 2 * (U / (2 * t)) := by
    rw [mul_div_assoc', mul_div_mul_left U t two_ne_zero]
  have h5 : 2 / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  show (m : ℝ) * (1 + 4 / 2 ^ k) ≤ U - U / (2 * t)
  linarith

private lemma main_ineq (κ α A₁ c₁ u t U G m' : ℝ) (m : ℕ) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hA₁ : 1 ≤ A₁) (hc₁ : 1 ≤ c₁) (hu0 : 0 < u) (hu3 : 3 ≤ u) (ht0 : 0 < t) (ht4 : 7 ≤ t)
    (htdef : t = Real.log u) (hU : U = α * u) (hG0 : 0 < G) (hG1 : 1 ≤ G) (hGle : G ≤ 5 * c₁ * Real.log t)
    (hlogG : Real.log G ≤ Real.log (5 * c₁) + Real.log (Real.log t))
    (hm' : m' = U * (1 - 2 / t)) (hm'0 : 0 < m') (hmge : m' ≤ m) (hmr : (0 : ℝ) < m)
    (hr : Real.exp 1 * G / m ≤ 1 / 2)
    (hlogt : 2 * (3 + Real.log (5 * c₁) + |Real.log κ| + |Real.log (κ / α)|) ≤ Real.log t)
    (hUt : (3 + 60 * c₁ * A₁) * t ≤ U) :
    Real.exp 1 * (4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m) ≤
      Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) := by
  have htne : t ≠ 0 := ht0.ne'
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hU0 : 0 < U := by rw [hU]; positivity
  have h2t : 2 / t ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
  have hl5 : 0 ≤ Real.log (5 * c₁) := Real.log_nonneg (by linarith)
  have hlogt1 : 1 ≤ Real.log t := by
    have := abs_nonneg (Real.log κ); have := abs_nonneg (Real.log (κ / α)); linarith
  have hlogG0 : 0 ≤ Real.log G := Real.log_nonneg hG1
  set r : ℝ := Real.exp 1 * G / m with hrdef
  have hr0 : 0 < r := by positivity
  set LG := Real.log G
  set Lm := Real.log m'
  have hlogr : Real.log r ≤ 1 + LG - Lm := by
    have h1 : r ≤ Real.exp 1 * G / m' := by
      rw [hrdef]; exact div_le_div_of_nonneg_left (by positivity) hm'0 hmge
    have h2 := Real.log_le_log hr0 h1
    rw [Real.log_div (by positivity) hm'0.ne', Real.log_mul he0.ne' hG0.ne', Real.log_exp] at h2
    exact h2
  have hlogr0 : Real.log r ≤ 0 := Real.log_nonpos hr0.le (by linarith)
  have hrm : r ^ m = Real.exp (m * Real.log r) := by
    rw [Real.exp_nat_mul, Real.exp_log hr0]
  have hexp1 : (m : ℝ) * Real.log r ≤ m' * (1 + LG - Lm) := by
    have h1 : (m : ℝ) * Real.log r ≤ m' * Real.log r := mul_le_mul_of_nonpos_right hmge hlogr0
    have h2 : m' * Real.log r ≤ m' * (1 + LG - Lm) := mul_le_mul_of_nonneg_left hlogr hm'0.le
    linarith
  -- log m' ≥ log α + t - 4/t
  have hLm : Real.log α + t - 4 / t ≤ Lm := by
    have h1 : Lm = Real.log α + t + Real.log (1 - 2 / t) := by
      show Real.log m' = _
      rw [hm', hU, Real.log_mul (by positivity) (by linarith), Real.log_mul hα.ne' hu0.ne', ← htdef]
    have h2 : -(4 / t) ≤ Real.log (1 - 2 / t) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - 2 / t by linarith)
      have h4 : (1 - 2 / t)⁻¹ ≤ 1 + 4 / t := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have : (1 + 4 / t) * (1 - 2 / t) = 1 + 2 / t - 8 / t * (1 / t) := by field_simp; ring
        rw [this]
        have : 8 / t * (1 / t) ≤ 2 / t := by
          rw [show 8 / t * (1 / t) = (8 / t) / t by ring, div_le_div_iff_of_pos_right ht0]
          rw [div_le_iff₀ ht0]; linarith
        linarith
      linarith
    linarith
  set Z : ℝ := 1 + LG - Real.log α - t + 4 / t with hZ
  have hlα : Real.log α ≤ 0 := Real.log_nonpos hα.le hα1
  have hstep1 : m' * (1 + LG - Lm) ≤ m' * Z := by
    apply mul_le_mul_of_nonneg_left _ hm'0.le; rw [hZ]; linarith
  have hZt : -Z ≤ t := by
    rw [hZ]; have : 0 ≤ 4 / t := by positivity
    linarith
  have hstep2 : m' * Z ≤ U * (Z + 2) := by
    have e1 : m' * Z = U * Z - (2 / t * U) * Z := by rw [hm']; ring
    have e2 : (2 / t * U) * (-Z) ≤ (2 / t * U) * t := mul_le_mul_of_nonneg_left hZt (by positivity)
    have e3 : (2 / t * U) * t = 2 * U := by field_simp
    nlinarith
  -- log log 3u ≥ log t
  have hLL3 : Real.log t ≤ Real.log (Real.log (3 * u)) := by
    apply Real.log_le_log ht0
    rw [htdef]; exact Real.log_le_log hu0 (by linarith)
  have hllt : Real.log (Real.log t) ≤ Real.log t / 2 := log_le_half _ (by linarith)
  have habs1 : -Real.log κ ≤ |Real.log κ| := neg_le_abs _
  set br : ℝ := Real.log (Real.log (3 * u)) + Real.log κ - 1 - LG - 4 / t with hbr
  have h4t : 4 / t ≤ 1 := by rw [div_le_iff₀ ht0]; linarith
  have hbr1 : 1 ≤ br := by
    rw [hbr]
    have : 0 ≤ |Real.log (κ / α)| := abs_nonneg _
    linarith
  have hAG : 1 + Real.log 4 + A₁ * G ≤ U := by
    have h1 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have := Real.log_two_lt_d9; linarith
    have h2 : Real.log t ≤ t := by have := Real.log_le_sub_one_of_pos ht0; linarith
    have h3 : A₁ * G ≤ A₁ * (5 * c₁ * t) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : 5 * c₁ * Real.log t ≤ 5 * c₁ * t := mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    have h4 : 0 ≤ c₁ * A₁ * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ht0.le
    nlinarith
  have hUbr : U ≤ U * br := le_mul_of_one_le_right hU0.le hbr1
  have hlog4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  have hκα : Real.log (κ / α) = Real.log κ - Real.log α := Real.log_div hκ.ne' hα.ne'
  have hfinal : 1 + Real.log 4 + A₁ * G + m' * (1 + LG - Lm) ≤
      -α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2) := by
    have e : -α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2) =
        U * (Z + 2) + U * br := by
      rw [hκα, hZ, hbr, hU, ← htdef]; ring
    rw [e]; linarith
  calc Real.exp 1 * (4 * Real.exp (A₁ * G) * r ^ m)
      = Real.exp (1 + Real.log 4 + A₁ * G + m * Real.log r) := by
        rw [hrm, Real.exp_add, Real.exp_add, Real.exp_add, hlog4]; ring
    _ ≤ Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) := by
        apply Real.exp_le_exp.mpr; linarith

private lemma final_le_one (κ α u t : ℝ) (hα : 0 < α) (hu0 : 0 < u) (hu3 : 3 ≤ u) (ht0 : 0 < t)
    (htdef : t = Real.log u) (hlt : 6 + 2 * |Real.log (κ / α)| ≤ t) :
    Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have h1 : Real.log (Real.log (3 * u)) ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num) ht0.ne']
    apply Real.log_le_log (Real.log_pos (by linarith))
    rw [htdef, ← Real.log_rpow hu0]
    apply Real.log_le_log (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have h2 : Real.log t ≤ t / 2 := log_le_half t ht0
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : Real.log (κ / α) ≤ |Real.log (κ / α)| := le_abs_self _
  have h5 : 0 ≤ Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2 := by
    have : 0 ≤ |Real.log κ| := abs_nonneg _
    rw [← htdef]; linarith
  have : 0 ≤ α * u := by positivity
  nlinarith

end P245eParam

open P245eParam in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_param (κ α A₁ c₁ : ℝ) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁)
    (hc₁ : 1 ≤ c₁) :
    ∃ u₀ : ℝ, 3 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ k m : ℕ, 2 ≤ k ∧ Even m ∧ 0 < m ∧
      (m : ℝ) * (1 + 4 / 2 ^ k) ≤ α * u - α * u / (2 * Real.log u) ∧
      Real.exp 1 * (k * c₁) / m ≤ 1 / 2 ∧
      Real.exp 1 * (4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m) ≤
        Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ∧
      Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ≤ 1 := by
  set T₀ : ℝ := Real.exp (2 * (3 + Real.log (5 * c₁) + |Real.log κ| + |Real.log (κ / α)|)) with hT₀
  clear_value T₀
  set Kc : ℝ := (3 + 60 * c₁ * A₁) / α with hKc
  clear_value Kc
  have hKc0 : 0 < Kc := by rw [hKc]; positivity
  refine ⟨max 3 (max (Real.exp T₀) (4 * Kc ^ 2)), le_max_left _ _, ?_⟩
  intro u hu
  have hu3 : 3 ≤ u := le_trans (le_max_left _ _) hu
  have huT : Real.exp T₀ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have huK : 4 * Kc ^ 2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hu0 : 0 < u := by linarith
  set t : ℝ := Real.log u with htdef
  clear_value t
  have hl5 : 0 ≤ Real.log (5 * c₁) := Real.log_nonneg (by linarith)
  set Λ : ℝ := 3 + Real.log (5 * c₁) + |Real.log κ| + |Real.log (κ / α)| with hΛ
  clear_value Λ
  have hΛ3 : 3 ≤ Λ := by
    have := abs_nonneg (Real.log κ); have := abs_nonneg (Real.log (κ / α)); linarith
  have htT : T₀ ≤ t := by
    rw [htdef]; have := Real.log_le_log (Real.exp_pos _) huT; rwa [Real.log_exp] at this
  have hT₀big : 1 + 2 * Λ ≤ T₀ := by
    rw [hT₀]; have := Real.add_one_le_exp (2 * Λ); linarith
  have ht4 : 7 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have hlogt : 2 * Λ ≤ Real.log t := by
    have h1 : Real.log T₀ ≤ Real.log t := Real.log_le_log (by rw [hT₀]; exact Real.exp_pos _) htT
    rw [hT₀, Real.log_exp] at h1
    linarith [hΛ]
  have hlogt1 : 1 ≤ Real.log t := by linarith
  -- αu ≥ (3 + 60 c₁ A₁) t
  have hUt : (3 + 60 * c₁ * A₁) * t ≤ α * u := by
    have hsq : 2 * Kc ≤ Real.sqrt u := by
      rw [show 2 * Kc = Real.sqrt ((2 * Kc) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt; nlinarith
    have hlog : t ≤ 2 * Real.sqrt u := by
      have h := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at h
      rw [htdef]; linarith
    have hsu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
    have h1 : Kc * t ≤ u := by
      have := mul_le_mul_of_nonneg_left hlog hKc0.le
      nlinarith [Real.sqrt_nonneg u]
    have h2 : α * (Kc * t) = (3 + 60 * c₁ * A₁) * t := by rw [hKc]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]
  set U : ℝ := α * u with hU
  clear_value U
  have hU0 : 0 < U := by rw [hU]; positivity
  -- the choice of k
  have hlb0 : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by linarith)
  set k : ℕ := ⌈Real.logb 2 t⌉₊ + 2 with hk
  clear_value k
  have hk2 : 2 ≤ k := by omega
  have h2k : 4 * t ≤ (2 : ℝ) ^ k := by
    have h1 : t ≤ (2 : ℝ) ^ (⌈Real.logb 2 t⌉₊) := by
      rw [← Real.rpow_natCast]
      calc t = (2 : ℝ) ^ (Real.logb 2 t) := (Real.rpow_logb (by norm_num) (by norm_num) ht0).symm
        _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 t⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [hk, pow_add]; norm_num; linarith
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hkle : (k : ℝ) ≤ 2 * Real.log t + 3 := by
    have h1 : (⌈Real.logb 2 t⌉₊ : ℝ) < Real.logb 2 t + 1 := Nat.ceil_lt_add_one hlb0
    have h2 : Real.logb 2 t ≤ 2 * Real.log t := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.log t := by linarith
      nlinarith
    rw [hk]; push_cast; linarith
  set G : ℝ := k * c₁ with hG
  clear_value G
  have hG2 : 2 ≤ G := by
    rw [hG]; have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  have hG0 : 0 < G := by linarith
  have hGle : G ≤ 5 * c₁ * Real.log t := by
    rw [hG]; nlinarith
  have hlogG : Real.log G ≤ Real.log (5 * c₁) + Real.log (Real.log t) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log hG0 (by linarith)
  have hlogG0 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  -- the choice of m
  set m' : ℝ := U * (1 - 2 / t) with hm'
  clear_value m'
  have h2t : 2 / t ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
  have hm'half : U / 2 ≤ m' := by rw [hm']; nlinarith
  have hm'0 : 0 < m' := by linarith
  set m : ℕ := 2 * ⌈m' / 2⌉₊ with hmdef
  clear_value m
  have hmge : m' ≤ m := by
    have := Nat.le_ceil (m' / 2)
    rw [hmdef]; push_cast; linarith
  have hmlt : (m : ℝ) < m' + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ m' / 2 by positivity)
    rw [hmdef]; push_cast; linarith
  have hmpos : 0 < m := by
    have : 0 < ⌈m' / 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [hmdef]; omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  -- r ≤ 1/2
  have hr : Real.exp 1 * G / m ≤ 1 / 2 := by
    rw [div_le_iff₀ hmr]
    have h1 : Real.exp 1 * G ≤ 3 * (5 * c₁ * Real.log t) := by
      apply mul_le_mul he3.le hGle hG0.le (by norm_num)
    have h2 : Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos ht0; linarith
    have h4 : 15 * c₁ * Real.log t ≤ 15 * c₁ * t := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 60 * c₁ * t * 1 ≤ 60 * c₁ * t * A₁ :=
      mul_le_mul_of_nonneg_left hA₁ (by positivity)
    linarith [hUt, hm'half, hmge]
  refine ⟨k, m, hk2, ⟨⌈m' / 2⌉₊, by rw [hmdef]; ring⟩, hmpos,
    level_ineq U t m' c₁ A₁ m k ht0 ht4 hU0 hm' hmlt h2k hUt hc₁ hA₁,
    by rw [hG] at hr; exact hr, ?_, ?_⟩
  · rw [← hG]
    have := main_ineq κ α A₁ c₁ u t U G m' m hκ hα hα1 hA₁ hc₁ hu0 hu3 ht0 ht4 htdef hU hG0 (by linarith) hGle hlogG
      hm' hm'0 hmge hmr hr (by rw [hΛ] at hlogt; exact hlogt) hUt
    rwa [← htdef] at this
  · have h1 : 6 + 2 * |Real.log (κ / α)| ≤ t := by
      have : 0 ≤ |Real.log κ| := abs_nonneg _
      linarith [hT₀big, htT, hΛ]
    have := final_le_one κ α u t hα hu0 hu3 ht0 htdef h1
    rwa [← htdef] at this
