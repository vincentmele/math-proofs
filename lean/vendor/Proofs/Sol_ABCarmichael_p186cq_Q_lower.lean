/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_Q_lower`, Prove2Me theorem 47b31a6d-2e6d-5766-aaf7-8c1137d62449
  https://prove2.me/theorems/47b31a6d-2e6d-5766-aaf7-8c1137d62449
Submission 650341eb-4c28-4284-aceb-0379f0b7c7d9 by vincentmele,
  submitted 2026-12-23 05:22 UTC, accepted 2026-12-23 05:23 UTC.
Statement by vincentmele, published 2026-12-23 05:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_Q_lower`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cq_card_Q
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_ii (a b : ℝ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    IntervalIntegrable (fun v : ℝ => (Real.log v)⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀
  · refine Real.continuousOn_log.mono ?_
    intro v hv
    have : 4 ≤ v := by
      rcases Set.mem_uIcc.mp hv with h | h <;> linarith [h.1]
    exact (show (0:ℝ) < v by linarith).ne'
  · intro v hv
    have : 4 ≤ v := by
      rcases Set.mem_uIcc.mp hv with h | h <;> linarith [h.1]
    exact (Real.log_pos (by linarith)).ne'

end ABCarmichael

set_option maxHeartbeats 1000000 in
open ABCarmichael in
theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_Q_lower (B C₁ X D η N : ℝ) (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀))
    (hA : ∀ t ∈ A, IsUnit t) (hA1 : 1 ≤ A.card)
    (hB : 40 ≤ B) (hBC : B ≤ C₁) (hX : 100 ≤ X) (hXD : X ≤ D) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hN0 : 0 ≤ N) (hN : N ≤ 2 * X)
    (hmain : 10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * N)
    (hwin : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M),
      ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        B * Real.sqrt X * Real.log ((M : ℝ) * X)) :
    0.399 * (X / Real.log X) * (A.card : ℝ) ≤ (Nat.totient k₀ : ℝ) *
      ((((Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X)).filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
  classical
  have hk₀ : 1 ≤ k₀ := Nat.one_le_iff_ne_zero.2 (NeZero.ne k₀)
  have hk0 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hX0 : 0 < X := by linarith
  have hD100 : 100 ≤ D := by linarith
  set W : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X) with hW
  set s : ℝ := Real.sqrt X with hs
  set l : ℝ := Real.log X with hl
  set L : ℝ := Real.log (3 * D * k₀) with hL
  set Φ : ℝ := (Nat.totient k₀ : ℝ) with hΦ
  have hs10 : 10 ≤ s := by
    have h1 := Real.sq_sqrt hX0.le
    have h2 := Real.sqrt_nonneg X
    nlinarith
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hΦ1 : 1 ≤ Φ := by
    rw [hΦ]; exact_mod_cast Nat.totient_pos.2 hk₀
  have hD0 : 0 < D := by linarith
  have hk0p : (0 : ℝ) < k₀ := by linarith
  have hs0 : 0 < s := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  have hΦ0 : 0 < Φ := by linarith
  have hB0 : 0 < B := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hη2 : η ^ 2 ≤ 1 / 9 := by nlinarith
  have hbound : 10 ^ 4 * C₁ * Φ * (s * l ^ 2 * L) ≤ X := by
    have h1 : η ^ 2 * N ≤ 1 / 9 * (2 * X) := by
      calc η ^ 2 * N ≤ 1 / 9 * N := mul_le_mul_of_nonneg_right hη2 hN0
        _ ≤ 1 / 9 * (2 * X) := by linarith
    linarith
  have hu : 0 < X / l := by positivity
  set u : ℝ := X / l with hu_def
  have key : B * Φ * s * L * 10 ^ 4 ≤ u := by
    have hP0 : 0 ≤ Φ * s * L * l := by positivity
    have h1 : B * (Φ * s * L * l) ≤ C₁ * (Φ * s * L * l) := mul_le_mul_of_nonneg_right hBC hP0
    have h2 : C₁ * (Φ * s * L * l) ≤ C₁ * (Φ * s * L * l) * l :=
      le_mul_of_one_le_right (by positivity) hl1
    have h3 : C₁ * (Φ * s * L * l) * l = C₁ * Φ * (s * l ^ 2 * L) := by ring
    have h4 : 10 ^ 4 * (B * (Φ * s * L * l)) ≤ X := by nlinarith
    rw [hu_def, le_div_iff₀ (by linarith)]
    nlinarith
  have hlog : ∀ (M : ℕ) [NeZero M], (M : ℝ) ≤ D * k₀ → Real.log ((M : ℝ) * X) ≤ 2 * L := by
    intro M _ hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
    have h1 : (M : ℝ) * X ≤ (3 * D * k₀) ^ 2 := by
      have h0 : (M : ℝ) * X ≤ (D * k₀) * D := mul_le_mul hM hXD hX0.le (by positivity)
      have h00 : (D * k₀) * D ≤ (3 * D * k₀) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg D) hk0p.le) (by linarith : (0:ℝ) ≤ 9 * k₀ - 1)]
      linarith
    calc Real.log ((M : ℝ) * X) ≤ Real.log ((3 * D * k₀) ^ 2) :=
          Real.log_le_log (mul_pos (by linarith) hX0) h1
      _ = 2 * L := by rw [Real.log_pow, hL]; norm_num
  set E : ℝ := B * s * (2 * L) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hW0 : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M), ξ ≠ 1 → (M : ℝ) ≤ D * k₀ →
      ‖∑ q ∈ W, ξ (q : ZMod M)‖ ≤ E := by
    intro M _ ξ hne hM
    have := hwin M ξ
    rw [if_neg hne, sub_zero] at this
    refine this.trans ?_
    rw [hE]
    exact mul_le_mul_of_nonneg_left (hlog M hM) (by positivity)
  have hk0D : (k₀ : ℝ) ≤ D * k₀ := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ D - 1) hk0p.le]
  have hΦE : Φ * E ≤ 2 * u / 10 ^ 4 := by
    have : Φ * E = 2 * (B * Φ * s * L) := by rw [hE]; ring
    rw [this]
    linarith
  have hI : 0.4 * u ≤ ∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ := by
    have h1 : ∫ v in 0.55 * X..0.95 * X, (Real.log X)⁻¹ ≤ ∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (p186_ii _ _ (by linarith) (by linarith)) ?_
      intro v hv
      have hv0 : 1 < v := by linarith [hv.1]
      exact inv_anti₀ (Real.log_pos hv0) (Real.log_le_log (by linarith) (by linarith [hv.2]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have : (0.95 * X - 0.55 * X) * (Real.log X)⁻¹ = 0.4 * u := by
      rw [hu_def, hl, div_eq_mul_inv]; ring
    linarith
  have hW1 : 0.4 * u - E ≤ (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re := by
    have h1 := hwin k₀ 1
    rw [if_pos rfl] at h1
    have h2 : ‖∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀) -
        ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ)‖ ≤ E := by
      refine h1.trans ?_
      rw [hE]
      exact mul_le_mul_of_nonneg_left (hlog k₀ hk0D) (by positivity)
    have h3 := Complex.abs_re_le_norm (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀) -
        ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    have h4 := neg_abs_le ((∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re -
      ∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹)
    linarith
  have hcardQ := p186cq_card_Q k₀ A hA W E (0.4 * u - E) hE0
    (fun ψ hψ => hW0 k₀ ψ hψ hk0D) hW1
  have hQlow : 0.399 * u * A.card ≤ Φ * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
    have hEΦ : E ≤ Φ * E := by nlinarith
    have h1 : 0.399 * u ≤ 0.4 * u - E - Φ * E := by linarith
    have hA1' : (1 : ℝ) ≤ A.card := by exact_mod_cast hA1
    calc 0.399 * u * A.card = A.card * (0.399 * u) := by ring
      _ ≤ A.card * (0.4 * u - E - Φ * E) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = A.card * ((0.4 * u - E) - Φ * E) := by ring
      _ ≤ _ := hcardQ
  exact hQlow
