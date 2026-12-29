/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_subset_count`, Prove2Me theorem 359c8508-caf7-5f94-ab8e-bc3d38082090
  https://prove2.me/theorems/359c8508-caf7-5f94-ab8e-bc3d38082090
Submission 9789f083-1ab0-42c8-ad4c-9b6efe550f9e by vincentmele,
  submitted 2026-12-24 17:30 UTC, accepted 2026-12-24 17:31 UTC.
Statement by vincentmele, published 2026-12-24 17:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_subset_count`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_character_gap
import Theorems.Thm_HigherCarmichael_p210n_fourier_step
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_logpow (n : ℕ) (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ n ≤ c * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (n : ℝ) hr).bound hc,
    eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hl : 0 ≤ Real.log x := Real.log_nonneg h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hx
  exact hx

private theorem p210n_sc_cond (x σ b K C₁ W N M : ℝ) (hC : 0 < C₁) (hW : W = |K| + 8)
    (hxpos : 0 < x) (hxσ : 1 ≤ x ^ σ) (hxl : 1 ≤ Real.log x) (hM : 2 ≤ M)
    (hlogM : Real.log M ≤ |K| * x ^ σ) (hN : x ^ (1 - b) ≤ N)
    (hx1 : (Real.log x) ^ 3 ≤ 1 / (C₁ * W) * x ^ (1 / 2 - b - σ)) :
    Real.sqrt x * (Real.log x) ^ 2 * Real.log (M * x) ≤ N / C₁ := by
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hW8 : 8 ≤ W := by rw [hW]; linarith
  have hMpos : 0 < M := by linarith
  have hlMx : Real.log (M * x) ≤ W * x ^ σ * Real.log x := by
    rw [Real.log_mul hMpos.ne' hxpos.ne']
    have t1 : |K| * x ^ σ * 1 ≤ |K| * x ^ σ * Real.log x :=
      mul_le_mul_of_nonneg_left hxl (by positivity)
    have t2 : 1 * Real.log x ≤ x ^ σ * Real.log x :=
      mul_le_mul_of_nonneg_right hxσ (by linarith)
    have t3 : x ^ σ * Real.log x ≥ 0 := by positivity
    rw [hW]
    nlinarith
  have hlx0 : 0 ≤ Real.log x := by linarith
  have hWpos : 0 < W := by linarith
  calc Real.sqrt x * (Real.log x) ^ 2 * Real.log (M * x)
      ≤ x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 * (W * x ^ σ * Real.log x) := by
        rw [Real.sqrt_eq_rpow]
        gcongr
    _ = W * x ^ ((1 / 2 : ℝ) + σ) * (Real.log x) ^ 3 := by
        rw [Real.rpow_add hxpos]; ring
    _ ≤ W * x ^ ((1 / 2 : ℝ) + σ) * (1 / (C₁ * W) * x ^ (1 / 2 - b - σ)) := by gcongr
    _ = x ^ ((1 / 2 : ℝ) + σ + (1 / 2 - b - σ)) / C₁ := by
        rw [Real.rpow_add hxpos ((1 / 2 : ℝ) + σ) (1 / 2 - b - σ)]
        field_simp
    _ = x ^ (1 - b) / C₁ := by congr 2; ring
    _ ≤ N / C₁ := by gcongr

private theorem p210n_sc_gamma (x σ b ε C₁ W N m Lg a : ℝ) (hC : 0 < C₁) (hW8 : 8 ≤ W) (hε : 0 < ε)
    (hb : 0 ≤ b) (hxpos : 0 < x) (hx1' : 1 ≤ x) (hLg : 1 ≤ Lg)
    (ha : a = σ + 2 * b + 2 * ε) (hN : x ^ (1 - b) ≤ N) (hm1 : x ^ a ≤ m)
    (hx3 : Lg ^ 2 ≤ 4 / (10 ^ 4 * C₁ ^ 2 * W) * x ^ (2 * ε))
    (hx4 : W * 3 / ε ^ 2 ≤ x ^ (2 * ε)) :
    W * x ^ σ ≤ 4 * (N / (100 * C₁ * x * Lg)) ^ 2 * m ∧ W * x ^ σ ≤ ε ^ 2 * m / 3 ∧
      x ^ σ * x ^ (2 * ε) ≤ m := by
  have hWpos : 0 < W := by linarith
  have hg0 : x ^ (1 - b) / (100 * C₁ * x * Lg) ≤ N / (100 * C₁ * x * Lg) := by
    gcongr
  have hg0pos : 0 ≤ x ^ (1 - b) / (100 * C₁ * x * Lg) := by positivity
  have hpow : (x ^ (1 - b)) ^ 2 * x ^ a = x ^ 2 * x ^ (σ + 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos,
      show (x : ℝ) ^ (2 : ℕ) = x ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_add hxpos]
    congr 1; push_cast; rw [ha]; ring
  have hg2a : (x ^ (1 - b) / (100 * C₁ * x * Lg)) ^ 2 * x ^ a =
      x ^ (σ + 2 * ε) / (10 ^ 4 * C₁ ^ 2 * Lg ^ 2) := by
    rw [div_pow, div_mul_eq_mul_div, hpow]
    field_simp
    ring
  have hB : 10 ^ 4 * C₁ ^ 2 * Lg ^ 2 ≤ 4 * x ^ (2 * ε) / W := by
    have := mul_le_mul_of_nonneg_left hx3 (by positivity : (0 : ℝ) ≤ 10 ^ 4 * C₁ ^ 2)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hWx : W * x ^ σ ≤ 4 * (x ^ (σ + 2 * ε) / (10 ^ 4 * C₁ ^ 2 * Lg ^ 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h3 : W * x ^ σ * (10 ^ 4 * C₁ ^ 2 * Lg ^ 2) ≤ W * x ^ σ * (4 * x ^ (2 * ε) / W) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [Real.rpow_add hxpos]
    field_simp
  have h4 : 4 * (x ^ (1 - b) / (100 * C₁ * x * Lg)) ^ 2 * x ^ a ≤
      4 * (N / (100 * C₁ * x * Lg)) ^ 2 * m := by
    gcongr
  have hγ2m : W * x ^ σ ≤ 4 * (N / (100 * C₁ * x * Lg)) ^ 2 * m := by
    calc W * x ^ σ ≤ 4 * (x ^ (σ + 2 * ε) / (10 ^ 4 * C₁ ^ 2 * Lg ^ 2)) := hWx
      _ = 4 * (x ^ (1 - b) / (100 * C₁ * x * Lg)) ^ 2 * x ^ a := by rw [← hg2a]; ring
      _ ≤ _ := h4
  have hma : x ^ σ * x ^ (2 * ε) ≤ m := by
    rw [← Real.rpow_add hxpos]
    exact (Real.rpow_le_rpow_of_exponent_le hx1' (by rw [ha]; linarith)).trans hm1
  refine ⟨hγ2m, ?_, hma⟩
  have hxs : 0 < x ^ σ := by positivity
  have h5 : x ^ σ * (W * 3 / ε ^ 2) ≤ x ^ σ * x ^ (2 * ε) :=
    mul_le_mul_of_nonneg_left hx4 hxs.le
  have h6 : ε ^ 2 * (x ^ σ * (W * 3 / ε ^ 2)) ≤ ε ^ 2 * m :=
    mul_le_mul_of_nonneg_left (h5.trans hma) (by positivity)
  have : ε ^ 2 * (x ^ σ * (W * 3 / ε ^ 2)) = 3 * (W * x ^ σ) := by field_simp
  rw [this] at h6
  linarith

private theorem p210n_sc_final (x σ b ε W M Sc N m a Fc : ℝ) (hσ : 0 < σ) (hb : 0 ≤ b) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hxpos : 0 < x) (hx1' : 1 ≤ x) (hLg : 1 ≤ Real.log x) (hW8 : 8 ≤ W) (hM : 2 ≤ M)
    (ha : a = σ + 2 * b + 2 * ε) (hu0 : 0 < 1 - σ - 3 * b - 3 * ε)
    (hx4 : W * 3 / ε ^ 2 ≤ x ^ (2 * ε)) (hx5 : 8 ≤ x ^ ε)
    (hN : x ^ (1 - b) ≤ N) (hS : N / 2 ≤ Sc) (hm1 : x ^ a ≤ m) (hm2 : m < x ^ a + 1)
    (hma : x ^ σ * x ^ (2 * ε) ≤ m)
    (hlog2 : Real.log (2 * M) ≤ W * x ^ σ)
    (hFc : (Sc / m) ^ ((1 - ε) * m) / (2 * M) ≤ Fc) :
    x ^ ((1 - σ - 3 * b - 5 * ε) * m) ≤ Fc := by
  have hxσ : 1 ≤ x ^ σ := Real.one_le_rpow hx1' hσ.le
  have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx1' (by rw [ha]; linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  have hsplit : x ^ (1 - b) = x ^ a * x ^ (1 - b - a) := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  set u : ℝ := 1 - σ - 3 * b - 3 * ε with hu
  have hsplit2 : x ^ (1 - b - a) = x ^ u * x ^ ε := by
    rw [← Real.rpow_add hxpos]; congr 1; rw [ha, hu]; ring
  have hu1 : u ≤ 1 := by rw [hu]; linarith
  have hSm : x ^ u ≤ Sc / m := by
    rw [le_div_iff₀ hmpos]
    have h7 : x ^ (1 - b) = x ^ a * (x ^ u * x ^ ε) := by rw [hsplit, hsplit2]
    have h8 : 8 * (x ^ a * x ^ u) ≤ x ^ (1 - b) := by
      rw [h7]
      have : 0 ≤ x ^ a * x ^ u := by positivity
      nlinarith
    have h9 : x ^ u * m ≤ x ^ u * (2 * x ^ a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hpow1 : x ^ ((u - ε) * m) ≤ (Sc / m) ^ ((1 - ε) * m) := by
    have hexp : 0 ≤ (1 - ε) * (m : ℝ) := mul_nonneg (by linarith) hmpos.le
    calc x ^ ((u - ε) * m) ≤ x ^ (u * ((1 - ε) * m)) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1'
          have := mul_nonneg (mul_nonneg hε.le hmpos.le) (sub_nonneg.2 hu1)
          linarith [show u * ((1 - ε) * (m : ℝ)) - (u - ε) * m = ε * m * (1 - u) by ring]
      _ = (x ^ u) ^ ((1 - ε) * (m : ℝ)) := by rw [← Real.rpow_mul hxpos.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hSm hexp
  have h2Mx : 2 * M ≤ x ^ (ε * m) := by
    rw [Real.rpow_def_of_pos hxpos]
    have hMpos : 0 < 2 * M := by linarith
    calc 2 * M = Real.exp (Real.log (2 * M)) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp (Real.log x * (ε * m)) := by
          apply Real.exp_le_exp.2
          refine hlog2.trans ?_
          have hxs : 0 < x ^ σ := by positivity
          have h5 : x ^ σ * (W * 3 / ε ^ 2) ≤ x ^ σ * x ^ (2 * ε) :=
            mul_le_mul_of_nonneg_left hx4 hxs.le
          have h6 : x ^ σ * (W * 3 / ε ^ 2) ≤ m := h5.trans hma
          have h7 : W * x ^ σ ≤ ε * (x ^ σ * (W * 3 / ε ^ 2)) := by
            have : ε * (x ^ σ * (W * 3 / ε ^ 2)) = 3 * W * x ^ σ / ε := by field_simp
            rw [this, le_div_iff₀ hε]
            have : 0 ≤ W * x ^ σ := by positivity
            nlinarith
          have h8 : ε * (x ^ σ * (W * 3 / ε ^ 2)) ≤ ε * m :=
            mul_le_mul_of_nonneg_left h6 hε.le
          have h9 : ε * (m : ℝ) * 1 ≤ ε * m * Real.log x :=
            mul_le_mul_of_nonneg_left hLg (by positivity)
          nlinarith
  have hfin : x ^ ((1 - σ - 3 * b - 5 * ε) * m) = x ^ ((u - ε) * m) / x ^ (ε * m) := by
    rw [← Real.rpow_sub hxpos]; congr 1; rw [hu]; ring
  rw [hfin]
  refine le_trans ?_ hFc
  have hN0 : 0 ≤ N := le_trans (Real.rpow_nonneg hxpos.le _) hN
  have hSc0 : 0 ≤ Sc := by linarith
  exact div_le_div₀ (Real.rpow_nonneg (div_nonneg hSc0 hmpos.le) _) hpow1 (by positivity) h2Mx

private theorem p210n_sc_h2m (x a b ε N Sc m : ℝ) (hxpos : 0 < x) (hx5 : 8 ≤ x ^ ε)
    (hexp : ε ≤ 1 - b - a) (hx1' : 1 ≤ x) (hxa1 : 1 ≤ x ^ a) (hN : x ^ (1 - b) ≤ N)
    (hS : N / 2 ≤ Sc) (hm2 : m < x ^ a + 1) : 2 * m ≤ Sc := by
  have hsplit : x ^ (1 - b) = x ^ a * x ^ (1 - b - a) := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  have hxe : 8 ≤ x ^ (1 - b - a) := le_trans hx5 (Real.rpow_le_rpow_of_exponent_le hx1' hexp)
  have h8 : x ^ a * 8 ≤ x ^ (1 - b) := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_left hxe (by positivity)
  linarith

private theorem p210n_sc_logs (x σ K W M : ℝ) (hW : W = |K| + 8) (hxσ : 1 ≤ x ^ σ) (hM : 2 ≤ M)
    (hlogM : Real.log M ≤ |K| * x ^ σ) :
    Real.log (8 * M) ≤ W * x ^ σ ∧ Real.log (2 * M) ≤ W * x ^ σ := by
  have hMpos : 0 < M := by linarith
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have t : |K| * x ^ σ + 8 * x ^ σ = W * x ^ σ := by rw [hW]; ring
  constructor
  · rw [Real.log_mul (by norm_num) hMpos.ne']
    have : Real.log 8 ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
    linarith
  · rw [Real.log_mul (by norm_num) hMpos.ne']
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_subset_count (hGRH : ABCarmichael.GRHStatement) (σ b ε K : ℝ)
    (hσ : 0 < σ) (hb : 0 ≤ b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : σ + b < 1 / 2) (h2 : σ + 3 * b + 3 * ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℕ, 2 ≤ M → Real.log M ≤ K * x ^ σ →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p M) →
        x ^ (1 - b) ≤ (P.card : ℝ) →
        ∃ m : ℕ, x ^ (σ + 2 * b + 2 * ε) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (σ + 2 * b + 2 * ε) + 1 ∧
          ∃ F : Finset (Finset ℕ), (∀ B ∈ F, B ⊆ P ∧ ∏ p ∈ B, p ≡ 1 [MOD M] ∧
              (1 - ε) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + ε) * m) ∧
            x ^ ((1 - σ - 3 * b - 5 * ε) * m) ≤ (F.card : ℝ) := by
  obtain ⟨C₁, X₁, hC₁, H⟩ := character_gap hGRH
  set W : ℝ := |K| + 8 with hW
  have hKW : K ≤ |K| := le_abs_self K
  have hW8 : 8 ≤ W := by have := abs_nonneg K; linarith
  have hC0 : 0 < C₁ := by linarith
  set a : ℝ := σ + 2 * b + 2 * ε with ha
  have hρ : 0 < 1 / 2 - b - σ := by linarith
  have e1 := p210n_logpow 3 (1 / 2 - b - σ) (1 / (C₁ * W)) hρ (by positivity)
  have e3 := p210n_logpow 2 (2 * ε) (4 / (10 ^ 4 * C₁ ^ 2 * W)) (by positivity) (by positivity)
  have e4 : ∀ᶠ x : ℝ in atTop, W * 3 / ε ^ 2 ≤ x ^ (2 * ε) :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).eventually_ge_atTop _
  have e5 : ∀ᶠ x : ℝ in atTop, 8 ≤ x ^ ε :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop _
  have hu0 : 0 < 1 - σ - 3 * b - 3 * ε := by linarith
  filter_upwards [e1, e3, e4, e5, eventually_ge_atTop X₁, eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx1 hx3 hx4 hx5 hxX hx3' hxl
  intro M hM hlogM P hP hPc
  have hxpos : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hxσ : 1 ≤ x ^ σ := Real.one_le_rpow hx1' hσ.le
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM' : Real.log M ≤ |K| * x ^ σ :=
    hlogM.trans (mul_le_mul_of_nonneg_right hKW (by linarith))
  have hN1 : 1 ≤ (P.card : ℝ) := le_trans (Real.one_le_rpow hx1' (by linarith)) hPc
  have hN1' : 1 ≤ P.card := by exact_mod_cast hN1
  obtain ⟨hlog8, hlog2⟩ := p210n_sc_logs x σ K W M hW hxσ hM2 hlogM'
  have hcond := p210n_sc_cond x σ b K C₁ W (P.card : ℝ) M hC0 hW hxpos hxσ hxl hM2 hlogM' hPc hx1
  obtain ⟨S, hSP, hS2, hgapS⟩ := H x hxX M hM P hP hN1' hcond
  have hScop : ∀ p ∈ S, Nat.Coprime p M := fun p hp => (hP p (hSP hp)).2.2.2
  set m : ℕ := ⌈x ^ a⌉₊ with hm
  have hm1 : x ^ a ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : (m : ℝ) < x ^ a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx1' (by rw [ha]; linarith)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  obtain ⟨hγ2m, hchern, hma⟩ := p210n_sc_gamma x σ b ε C₁ W (P.card : ℝ) m
    (Real.log x) a hC0 hW8 hε hb hxpos hx1' hxl ha hPc hm1 hx3 hx4
  have hγpos : 0 < (P.card : ℝ) / (100 * C₁ * x * Real.log x) := by
    have : 0 < Real.log x := by linarith
    positivity
  have h2m : 2 * m ≤ S.card := by
    have := p210n_sc_h2m x a b ε (P.card : ℝ) (S.card : ℝ) m hxpos hx5 (by rw [ha]; linarith)
      hx1' hxa1 hPc hS2 hm2
    exact_mod_cast this
  obtain ⟨F, hF, hFc⟩ := p210n_fourier_step M hM S hScop _ hγpos m ε hm0 h2m hε hε1
    (hlog8.trans hγ2m) (hlog8.trans hchern) hgapS
  refine ⟨m, hm1, hm2.le, F, fun B hB => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hF B hB
    exact ⟨h1.trans hSP, h2, h3, h4⟩
  · exact p210n_sc_final x σ b ε W M (S.card : ℝ) (P.card : ℝ) m a (F.card : ℝ)
      hσ hb hε hε1 hxpos hx1' hxl hW8 hM2 ha hu0 hx4 hx5 hPc hS2 hm1 hm2 hma hlog2 hFc
