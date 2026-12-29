/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_Q_small`, Prove2Me theorem 6b5837ab-7a1f-5c57-9b38-d7b2e5ff1777
  https://prove2.me/theorems/6b5837ab-7a1f-5c57-9b38-d7b2e5ff1777
Submission 7e851663-a655-436d-bf51-108bd62aa927 by vincentmele,
  submitted 2026-12-23 05:23 UTC, accepted 2026-12-23 05:25 UTC.
Statement by vincentmele, published 2026-12-23 05:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_Q_small`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cq_Q_lower
import Theorems.Thm_ABCarmichael_p186cq_charsum_Q
open Real Filter
open scoped Topology

namespace ABCarmichael


end ABCarmichael

set_option maxHeartbeats 1000000 in
open ABCarmichael in
theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_Q_small (B C₁ X D η N : ℝ) (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀))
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
    ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 1 ≤ f → (f : ℝ) ≤ D → χ.IsPrimitive → ¬ f ∣ k₀ →
      ‖∑ q ∈ ((Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X)).filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤
        0.008 * ((((Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X)).filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
  have hQlow := p186cq_Q_lower B C₁ X D η N k₀ A hA hA1 hB hBC hX hXD hη0 hη3 hN0 hN hmain hwin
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
  intro f χ hf1 hfD hprim hfk
  haveI : NeZero f := ⟨by omega⟩
  have hb := p186cq_charsum_Q k₀ f A hA W χ hprim hfk (D * k₀) E
    (mul_le_mul_of_nonneg_right hfD hk0p.le) hW0
  refine hb.trans ?_
  have hA1' : (1 : ℝ) ≤ A.card := by exact_mod_cast hA1
  have hAu : 0 ≤ u * A.card := mul_nonneg hu.le (Nat.cast_nonneg _)
  have hmul : Φ * (A.card * E) ≤ Φ * (0.008 * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ)) := by
    have e1 : Φ * (A.card * E) = A.card * (Φ * E) := by ring
    rw [e1]
    calc (A.card : ℝ) * (Φ * E) ≤ A.card * (2 * u / 10 ^ 4) :=
          mul_le_mul_of_nonneg_left hΦE (by linarith)
      _ ≤ 0.008 * (0.399 * u * A.card) := by nlinarith
      _ ≤ 0.008 * (Φ * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ)) := by linarith
      _ = Φ * (0.008 * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hΦ0
