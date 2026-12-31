/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_sifted_lower`, Prove2Me theorem 4546de97-1afa-5bb9-87d1-d4f0094290d6
  https://prove2.me/theorems/4546de97-1afa-5bb9-87d1-d4f0094290d6
Submission f4d5e8b0-62bc-48f3-abf6-36d6e2ffb3f3 by vincentmele,
  submitted 2026-12-30 18:14 UTC, accepted 2026-12-30 18:16 UTC.
Statement by vincentmele, published 2026-12-30 18:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sifted_lower`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_bombieri_vinogradov
import Theorems.Thm_LarsenShiftedCarmichael_p246h_sieve_lower_half
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sieve
import Theorems.Thm_LarsenShiftedCarmichael_p246s_inert_omega

open LarsenShiftedCarmichael Filter

namespace SQ1SL

private lemma li_cont (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
  · intro t ht
    exact (Real.log_pos (by linarith [ht.1])).ne'

private lemma li_lower (x : ℝ) (hx : 2 ≤ x) :
    (x - 2) / Real.log x ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : ∫ t in (2 : ℝ)..x, (1 / Real.log x) ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      ((li_cont x hx).intervalIntegrable)
    intro t ht
    have ht2 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le ht2 (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  calc (x - 2) / Real.log x = (x - 2) * (1 / Real.log x) := by ring
    _ ≤ _ := h1

private lemma li_nonneg (x : ℝ) (hx : 2 ≤ x) : 0 ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact (one_div_pos.mpr (Real.log_pos (by linarith [ht.1]))).le

/-- The level: with `D = ⌊x^(1/2-η/2)⌋` and `z = x^(1/2-η)`, `η/2 ≤ log D/log z - 1` and `log D/log z ≤ 5/4`. -/
private lemma t_bounds (η x : ℝ) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) (hx : 1 < x)
    (hz2 : 2 ≤ x ^ (1 / 2 - η)) (hlog2 : Real.log 2 ≤ η / 4 * Real.log x) :
    η / 2 ≤ Real.log (⌊x ^ (1 / 2 - η / 2)⌋₊ : ℕ) / Real.log (x ^ (1 / 2 - η)) - 1 ∧
      Real.log (⌊x ^ (1 / 2 - η / 2)⌋₊ : ℕ) / Real.log (x ^ (1 / 2 - η)) ≤ 5 / 4 := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  set y : ℝ := x ^ (1 / 2 - η / 2) with hy
  have hyz : x ^ (1 / 2 - η) ≤ y := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hy2 : 2 ≤ y := hz2.trans hyz
  have hlz : Real.log (x ^ (1 / 2 - η)) = (1 / 2 - η) * Real.log x := Real.log_rpow hx0 _
  have hly : Real.log y = (1 / 2 - η / 2) * Real.log x := Real.log_rpow hx0 _
  have hlz0 : 0 < Real.log (x ^ (1 / 2 - η)) := by rw [hlz]; apply mul_pos _ hlx; linarith
  have hD1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℕ) := by
    have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast this
  have hDy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hDy2 : y / 2 ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one y
    linarith
  have hlD1 : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hDy
  have hlD2 : Real.log y - Real.log 2 ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
    have := Real.log_le_log (by linarith) hDy2
    rw [Real.log_div (by linarith) (by norm_num)] at this
    exact this
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hlz0]
    rw [hlz]
    rw [hly] at hlD2
    nlinarith
  · rw [div_le_iff₀ hlz0, hlz]
    rw [hly] at hlD1
    nlinarith


private lemma v_lower (V K Lz Lx : ℝ) (hV0 : 0 < V) (hK1 : 1 ≤ K) (hlz0 : 0 < Lz) (hlzx : Lz ≤ Lx / 2)
    (h : V⁻¹ ≤ Real.sqrt (Lz / Real.log 2) * (1 + K / Real.log 2)) :
    Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 / Real.sqrt Lx ≤ V := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 < Lx := by linarith
  have hA : 0 < Real.sqrt (Lz / Real.log 2) * (1 + K / Real.log 2) := by
    apply mul_pos (Real.sqrt_pos.mpr (div_pos hlz0 hl2)); positivity
  have hV' : 1 / (Real.sqrt (Lz / Real.log 2) * (1 + K / Real.log 2)) ≤ V := by
    rw [div_le_iff₀ hA]
    have := mul_le_mul_of_nonneg_left h hV0.le
    rw [mul_inv_cancel₀ hV0.ne'] at this
    linarith
  refine le_trans ?_ hV'
  have hsz : Real.sqrt (Lz / Real.log 2) = Real.sqrt Lz / Real.sqrt (Real.log 2) :=
    Real.sqrt_div' _ hl2.le
  have hsq1 : Real.sqrt Lz * Real.sqrt 2 ≤ Real.sqrt Lx := by
    rw [← Real.sqrt_mul hlz0.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsx : 0 < Real.sqrt Lx := Real.sqrt_pos.mpr hlx
  have hsl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hl2
  have hsz0 : 0 < Real.sqrt Lz := Real.sqrt_pos.mpr hlz0
  have hK0 : 0 < 1 + K / Real.log 2 := by positivity
  rw [hsz, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 *
        (Real.sqrt Lz / Real.sqrt (Real.log 2) * (1 + K / Real.log 2))
      = Real.sqrt Lz * Real.sqrt 2 := by field_simp
    _ ≤ Real.sqrt Lx := hsq1
    _ = 1 * Real.sqrt Lx := by ring

private lemma lam_lower (η t Ch a : ℝ) (hη0 : 0 < η) (ht1 : η / 2 ≤ t - 1) (ht2 : t ≤ 5 / 4) (ha : 0 ≤ a)
    (hgam : a < 2 / 5 * Real.sqrt η / (max Ch 0 + 1)) :
    2 / 5 * Real.sqrt η ≤ Real.sqrt 2 * Real.sqrt (t - 1) / t - Ch * a := by
  have ht0 : 0 < t := by linarith
  have hl1 : 4 / 5 * Real.sqrt η ≤ Real.sqrt 2 * Real.sqrt (t - 1) / t := by
    have hst : Real.sqrt (η / 2) ≤ Real.sqrt (t - 1) := Real.sqrt_le_sqrt ht1
    have h22 : Real.sqrt 2 * Real.sqrt (η / 2) = Real.sqrt η := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    rw [le_div_iff₀ ht0]
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    calc 4 / 5 * Real.sqrt η * t ≤ 4 / 5 * Real.sqrt η * (5 / 4) :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ = Real.sqrt 2 * Real.sqrt (η / 2) := by rw [h22]; ring
      _ ≤ Real.sqrt 2 * Real.sqrt (t - 1) := mul_le_mul_of_nonneg_left hst hs2
  have hKh0 : 0 ≤ max Ch 0 := le_max_right _ _
  have hl2' : Ch * a ≤ 2 / 5 * Real.sqrt η := by
    calc Ch * a ≤ max Ch 0 * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
      _ ≤ (max Ch 0 + 1) * a := mul_le_mul_of_nonneg_right (by linarith) ha
      _ ≤ (max Ch 0 + 1) * (2 / 5 * Real.sqrt η / (max Ch 0 + 1)) :=
          mul_le_mul_of_nonneg_left hgam.le (by linarith)
      _ = 2 / 5 * Real.sqrt η := by field_simp
  linarith

private lemma mass_lower (x φW : ℝ) (hx4 : 4 ≤ x) (hφ : 0 < φW) :
    x / (2 * Real.log x * φW) ≤ (∫ t in (2 : ℝ)..x, 1 / Real.log t) / φW := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := li_lower x (by linarith)
  rw [le_div_iff₀ hφ]
  calc x / (2 * Real.log x * φW) * φW = x / 2 / Real.log x := by field_simp
    _ ≤ (x - 2) / Real.log x := by
        apply div_le_div_of_nonneg_right _ hlx.le; linarith
    _ ≤ _ := h1

private lemma log32 (x : ℝ) (hx1 : 1 < x) :
    Real.log x ^ ((3 : ℝ) / 2) = Real.log x * Real.sqrt (Real.log x) := by
  have hlx : 0 < Real.log x := Real.log_pos hx1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlx.le (by norm_num)]
  norm_num

private lemma main_low (x η c₀ cV φW X V lam : ℝ) (hx1 : 1 < x) (hφ : 0 < φW)
    (hc₀ : c₀ = cV * Real.sqrt 2 / (5 * φW))
    (hX : x / (2 * Real.log x * φW) ≤ X) (hV : cV * Real.sqrt 2 / Real.sqrt (Real.log x) ≤ V)
    (hcV : 0 < cV) (hlam : 2 / 5 * Real.sqrt η ≤ lam) (hη0 : 0 < η) :
    c₀ * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) ≤ X * V * lam := by
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlx
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  calc c₀ * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2)
      = x / (2 * Real.log x * φW) * (cV * Real.sqrt 2 / Real.sqrt (Real.log x)) *
          (2 / 5 * Real.sqrt η) := by
        rw [log32 x hx1, hc₀]; field_simp
    _ ≤ X * V * (2 / 5 * Real.sqrt η) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hX hV (by positivity) hX0
    _ ≤ _ := mul_le_mul_of_nonneg_left hlam (mul_nonneg hX0 hV0)

private lemma bv_absorb (x η c₀ CB : ℝ) (hx1 : 1 < x) (hc₀ : 0 < c₀) (hη0 : 0 < η)
    (h6 : (2 * |CB| / (c₀ * Real.sqrt η)) ^ 2 + 1 ≤ Real.log x) :
    CB * x / Real.log x ^ (2 : ℝ) ≤ c₀ / 2 * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) := by
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hx0 : 0 < x := by linarith
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  rw [Real.rpow_two, log32 x hx1]
  have hsx : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlx
  have hkey : CB ≤ c₀ / 2 * Real.sqrt η * Real.sqrt (Real.log x) := by
    have h1 : 2 * |CB| / (c₀ * Real.sqrt η) ≤ Real.sqrt (Real.log x) := by
      apply Real.le_sqrt_of_sq_le
      linarith
    have h2 : 2 * |CB| ≤ c₀ * Real.sqrt η * Real.sqrt (Real.log x) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have := le_abs_self CB
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
    Real.mul_self_sqrt hlx.le
  calc CB * x * (Real.log x * Real.sqrt (Real.log x))
      ≤ c₀ / 2 * Real.sqrt η * Real.sqrt (Real.log x) * x *
          (Real.log x * Real.sqrt (Real.log x)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hkey hx0.le
    _ = c₀ / 2 * Real.sqrt η * x * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x) *
          Real.log x) := by ring
    _ = c₀ / 2 * Real.sqrt η * x * Real.log x ^ 2 := by rw [hsq]; ring

private lemma level_ok (x η B : ℝ) (W : ℕ) (hW : 0 < W) (hx1 : 1 < x)
    (hlogB : Real.log x ^ B ≤ (1 / (W : ℝ)) * x ^ (η / 2)) (d : ℕ)
    (hd : d < ⌊x ^ (1 / 2 - η / 2)⌋₊) :
    d * W ≤ ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊ := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  apply Nat.le_floor
  have hdy : (d : ℝ) ≤ x ^ (1 / 2 - η / 2) := by
    have : (d : ℝ) < (⌊x ^ (1 / 2 - η / 2)⌋₊ : ℕ) := by exact_mod_cast hd
    exact (this.trans_le (Nat.floor_le (Real.rpow_nonneg hx0.le _))).le
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hlB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlx _
  push_cast
  calc (d : ℝ) * W ≤ x ^ (1 / 2 - η / 2) * W := mul_le_mul_of_nonneg_right hdy hW0.le
    _ ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-B) := by
      rw [Real.rpow_neg hlx.le, ← div_eq_mul_inv, le_div_iff₀ hlB]
      have hsplit : x ^ (1 / 2 : ℝ) = x ^ (1 / 2 - η / 2) * x ^ (η / 2) := by
        rw [← Real.rpow_add hx0]; norm_num
      rw [hsplit]
      have := mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hx0.le (1 / 2 - η / 2))
      calc x ^ (1 / 2 - η / 2) * ↑W * Real.log x ^ B
          = (W : ℝ) * (x ^ (1 / 2 - η / 2) * Real.log x ^ B) := by ring
        _ ≤ (W : ℝ) * (x ^ (1 / 2 - η / 2) * (1 / (W : ℝ) * x ^ (η / 2))) :=
            mul_le_mul_of_nonneg_left this hW0.le
        _ = x ^ (1 / 2 - η / 2) * x ^ (η / 2) := by field_simp

private lemma err_bound (S : BoundingSieve) (W D Q : ℕ) (hW : 0 < W) (f : ℕ → ℝ) (hf0 : ∀ q, 0 ≤ f q)
    (hrem : ∀ d ∈ S.prodPrimes.divisors, |S.rem d| = f (d * W))
    (hDQ : ∀ d : ℕ, d < D → d * W ≤ Q) :
    ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), |S.rem d| ≤
      ∑ q ∈ Finset.Icc 1 Q, f q := by
  have h1 : ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), |S.rem d| =
      ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), f (d * W) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact hrem d (Finset.mem_filter.mp hd).1
  have h2 : ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), f (d * W) =
      ∑ q ∈ (S.prodPrimes.divisors.filter (fun d : ℕ => d < D)).image (fun d => d * W), f q := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hW hab
  have hsub : (S.prodPrimes.divisors.filter (fun d : ℕ => d < D)).image (fun d => d * W) ⊆
      Finset.Icc 1 Q := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hd1, hdD⟩ := Finset.mem_filter.mp hd
    have hd0 : 1 ≤ d := Nat.pos_of_mem_divisors hd1
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hDQ d hdD⟩
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hf0 q)

private lemma eventually_facts (η γ B Kh M6 : ℝ) (W : ℕ) (hW : 0 < W) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6)
    (hγ : 0 < γ) (hKh0 : 0 ≤ Kh) :
    ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 2 ≤ x ^ (1 / 2 - η) ∧ 4 * Real.log 2 / η ≤ Real.log x ∧
      Real.log x ^ B ≤ (1 / (W : ℝ)) * x ^ (η / 2) ∧
      ((1 / 2 - η) * Real.log x) ^ (-γ) < 2 / 5 * Real.sqrt η / (Kh + 1) ∧ M6 ≤ Real.log x := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have t1 := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - η by linarith)
  have t2 := Real.tendsto_log_atTop
  have t3 := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < η / 2 by positivity)).def
    (show (0 : ℝ) < 1 / (W : ℝ) by positivity)
  have t4 : Tendsto (fun x : ℝ => ((1 / 2 - η) * Real.log x) ^ (-γ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hγ).comp
      (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < 1 / 2 - η) Real.tendsto_log_atTop)
  have t4' := t4.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / 5 * Real.sqrt η / (Kh + 1) by positivity))
  filter_upwards [eventually_ge_atTop (4 : ℝ), t1.eventually_ge_atTop 2,
    t2.eventually_ge_atTop (4 * Real.log 2 / η), t3, t4', t2.eventually_ge_atTop M6,
    eventually_gt_atTop (1 : ℝ)] with x h1 h2 h3 h4 h5 h6 h7
  have hlx : 0 < Real.log x := Real.log_pos h7
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h4
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end SQ1SL

open SQ1SL in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sifted_lower (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ c : ℕ, Nat.Coprime c W → ∀ x : ℝ, x₀ ≤ x →
      c₁ * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) ≤
        ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → ¬ ℓ ∣ W →
          jacobiSym v ℓ = -1 → x ^ (1 / 2 - η) ≤ (ℓ : ℝ)}.ncard : ℝ) := by
  have hW2 : 2 ∣ W := by
    have h : (2 : ℤ) ∣ (W : ℤ) := (Dvd.intro (4 * v) (by ring)).trans hWv
    exact_mod_cast h
  obtain ⟨K, hK1, hom⟩ := p246s_inert_omega v hv hv1 W hW hWv
  obtain ⟨Ch, γ, hγ, hsieve⟩ := p246h_sieve_lower_half
  obtain ⟨B, CB, hB, hBV⟩ := ABCarmichael.bombieri_vinogradov 2 two_pos
  have hφ : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcV0 : 0 < Real.sqrt (Real.log 2) / (1 + K / Real.log 2) := by
    apply div_pos (Real.sqrt_pos.mpr hl2); positivity
  have hc₀0 : 0 < Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 /
      (5 * (Nat.totient W : ℝ)) := by positivity
  refine ⟨Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 /
      (5 * (Nat.totient W : ℝ)) / 2, by positivity, ?_⟩
  intro η hη0 hη6
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (eventually_facts η γ B (max (Ch K) 0)
    ((2 * |CB| / (Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 /
      (5 * (Nat.totient W : ℝ)) * Real.sqrt η)) ^ 2 + 1) W hW hη0 hη6 hγ (le_max_right _ _))
  refine ⟨x₀, ?_⟩
  intro c hc x hx
  obtain ⟨hx4, hz2, hlogx, hlogB, hgam, hlog6⟩ := hx₀ x hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  obtain ⟨S, j, hpf, hnu, hmass, hj, hrem, hsift⟩ := p246j_sieve v W c hW hW2 hc x (x ^ (1 / 2 - η))
  have hlz : Real.log (x ^ (1 / 2 - η)) = (1 / 2 - η) * Real.log x := Real.log_rpow hx0 _
  have hlz0 : 0 < Real.log (x ^ (1 / 2 - η)) := by rw [hlz]; apply mul_pos _ hlx; linarith
  have hlog2' : Real.log 2 ≤ η / 4 * Real.log x := by
    have := (div_le_iff₀ hη0).mp hlogx
    linarith
  obtain ⟨ht1, ht2⟩ := t_bounds η x hη0 hη6 hx1 hz2 hlog2'
  -- the local product bound for S
  have hΩ : ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤ Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁) := by
    intro z₁ z₂ h1 h12
    rw [Finset.prod_congr rfl (fun p hp => by rw [hnu p (Finset.mem_filter.mp hp).1])]
    apply hom z₁ z₂ h1 h12
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp1, (hpf p hp1).1, (hpf p hp1).2.1, hp2.1, hp2.2⟩
  have hmass0 : 0 ≤ S.totalMass := by
    rw [hmass]; exact div_nonneg (li_nonneg x (by linarith)) hφ.le
  have hpfz : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < x ^ (1 / 2 - η) :=
    fun p hp => (hpf p hp).2.2
  have hmain := hsieve S K hK1 hmass0 hΩ ⌊x ^ (1 / 2 - η / 2)⌋₊ (x ^ (1 / 2 - η)) hz2 hpfz
    (by linarith) (by linarith)
  -- the product V
  have hp3 : ∀ p ∈ S.prodPrimes.primeFactors, (3 : ℝ) ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (hpf 2 hp).1 hW2
    have : 3 ≤ p := by have := hpp.two_le; omega
    exact_mod_cast this
  have hfac_pos : ∀ p ∈ S.prodPrimes.primeFactors, 0 < 1 - S.nu p := by
    intro p hp
    rw [hnu p hp]
    have h3 := hp3 p hp
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hV0 : 0 < ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p) := Finset.prod_pos hfac_pos
  have hVinv : (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p))⁻¹ ≤
      Real.sqrt (Real.log (x ^ (1 / 2 - η)) / Real.log 2) * (1 + K / Real.log 2) := by
    have hfilt : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < x ^ (1 / 2 - η)) =
        S.prodPrimes.primeFactors := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact ⟨by linarith [hp3 p hp], hpfz p hp⟩
    have h := hΩ 2 (x ^ (1 / 2 - η)) (le_refl _) hz2
    rw [hfilt, Finset.prod_inv_distrib] at h
    exact h
  have hlzx : Real.log (x ^ (1 / 2 - η)) ≤ Real.log x / 2 := by rw [hlz]; nlinarith
  have hVlow := v_lower _ K _ _ hV0 hK1 hlz0 hlzx hVinv
  have hlam := lam_lower η (Real.log (⌊x ^ (1 / 2 - η / 2)⌋₊ : ℕ) / Real.log (x ^ (1 / 2 - η)))
    (Ch K) (Real.log (x ^ (1 / 2 - η)) ^ (-γ)) hη0 ht1 ht2 (Real.rpow_nonneg hlz0.le _)
    (by rw [hlz]; exact hgam)
  have hX := mass_lower x (Nat.totient W : ℝ) hx4 hφ
  rw [← hmass] at hX
  have hlow := main_low x η _ _ (Nat.totient W : ℝ) _ _ _ hx1 hφ rfl hX hVlow hcV0 hlam hη0
  -- the remainder
  have hf0 : ∀ q : ℕ, 0 ≤ |((((Finset.range (⌊x⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℕ) : ℝ) -
        (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient q : ℝ)| := fun q => abs_nonneg _
  have herr := err_bound S W ⌊x ^ (1 / 2 - η / 2)⌋₊ ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊ hW _ hf0 hrem
    (fun d hd => level_ok x η B W hW hx1 hlogB d hd)
  have hbv : ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊,
      |((((Finset.range (⌊x⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℕ) : ℝ) -
        (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤ CB * x / Real.log x ^ (2 : ℝ) :=
    hBV x (by linarith) (fun _ => x) j (fun _ => ⟨by linarith, le_refl _⟩) hj
  have habs := bv_absorb x η _ CB hx1 hc₀0 hη0 hlog6
  rw [← hsift]
  have e : Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 /
      (5 * (Nat.totient W : ℝ)) * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) =
      2 * (Real.sqrt (Real.log 2) / (1 + K / Real.log 2) * Real.sqrt 2 /
      (5 * (Nat.totient W : ℝ)) / 2 * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2)) := by ring
  rw [e] at hlow
  linarith
