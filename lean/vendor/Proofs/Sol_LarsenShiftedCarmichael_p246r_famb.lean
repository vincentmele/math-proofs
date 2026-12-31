/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_famb`, Prove2Me theorem d2209a52-7014-5293-8f78-546ce4b4ff3e
  https://prove2.me/theorems/d2209a52-7014-5293-8f78-546ce4b4ff3e
Submission a43c57f0-6d08-4687-a2ec-64814e7606d8 by vincentmele,
  submitted 2026-12-30 01:14 UTC, accepted 2026-12-30 01:18 UTC.
Statement by vincentmele, published 2026-12-30 00:52 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_famb`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_far

/-!
# One far family with the bounds used in the union bound (Step 1–2 of Proposition 7.6)

`p246r_far` gives `η ≤ 1/2` and `F` with `|Ω| ≤ 128π² s (log₄(16π² s) + 1)² η² |F|`; with the weight bounds
`2|F| T₀ ≤ 3 L⁴ N μ(F)` and `μ(F) ≤ T₀` this gives `η² μ(F) ≥ T₀/(384 π² L⁴ y^ρ (lg + 1)²) ≥ X₀`, hence
`μ(F) ≥ 4X₀ ≥ X₀` and `η² ≥ X₀/T₀ ≥ 4/N_net²`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_famb (y ρ L T₀ X₀ : ℝ) (Nn : ℕ) (Q₀ T : Finset ℕ) (μ : Finset ℕ → ℝ)
    (hQ : ∀ q ∈ Q₀, q.Prime) (hTQ : T ⊆ Q₀) (hne : T.Nonempty) (hsy : (T.card : ℝ) ≤ y ^ ρ)
    (hN : 16 * (y ^ ρ) ^ 2 ≤ (Q₀.card : ℝ)) (hL : 0 < L) (hNn : 0 < Nn) (hT₀ : 0 < T₀)
    (hμlow : ∀ F ⊆ Q₀, 2 * (F.card : ℝ) * T₀ ≤ 3 * L ^ 4 * Q₀.card * μ F)
    (hμmono : ∀ F ⊆ Q₀, 0 ≤ μ F ∧ μ F ≤ T₀)
    (hX₀ : X₀ * (384 * Real.pi ^ 2 * L ^ 4 * y ^ ρ *
      (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2) ≤ T₀)
    (hNnX : 4 / (Nn : ℝ) ^ 2 * T₀ ≤ X₀)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧ X₀ ≤ μ F ∧ 2 / (Nn : ℝ) ≤ η ∧ X₀ ≤ η ^ 2 * μ F ∧
      ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) := by
  classical
  have hs1 : 1 ≤ T.card := Finset.card_pos.2 hne
  have hs1' : (1 : ℝ) ≤ T.card := by exact_mod_cast hs1
  have hyρ1 : 1 ≤ y ^ ρ := le_trans hs1' hsy
  have hNs : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card := by
    have h2 : (T.card : ℝ) ^ 2 ≤ (y ^ ρ) ^ 2 := pow_le_pow_left₀ (by positivity) hsy 2
    have h3 : (T.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
      calc (T.card : ℝ) = (T.card : ℝ) * 1 := (mul_one _).symm
        _ ≤ (T.card : ℝ) * T.card := mul_le_mul_of_nonneg_left hs1' (by positivity)
        _ = (T.card : ℝ) ^ 2 := (sq _).symm
    have : (4 * (T.card : ℝ) ^ 2 + 2 * T.card) ≤ Q₀.card := by linarith
    exact_mod_cast this
  obtain ⟨η, hη0, hη1, hfar⟩ := p246r_far Q₀ T hQ hTQ hs1 hNs χ htyp β
  set F := (Q₀ \ T).filter fun q : ℕ =>
    η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) with hF
  have hFQ : F ⊆ Q₀ := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  set lg := Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) with hlg
  have hpi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  have hlgs : Real.logb 4 (16 * Real.pi ^ 2 * T.card) ≤ lg := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left hsy (by positivity)
  have hlg0 : 0 ≤ Real.logb 4 (16 * Real.pi ^ 2 * T.card) := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ 16 * Real.pi ^ 2 := by linarith
    calc (1 : ℝ) ≤ 16 * Real.pi ^ 2 * 1 := by linarith
      _ ≤ 16 * Real.pi ^ 2 * T.card := mul_le_mul_of_nonneg_left hs1' (by positivity)
  have hNpos : (0 : ℝ) < Q₀.card := lt_of_lt_of_le (by
    have := pow_pos (by linarith : (0 : ℝ) < y ^ ρ) 2; linarith) hN
  have hΩ : (Q₀.card : ℝ) / 2 ≤ ((Q₀ \ T).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hTQ, Nat.cast_sub (Finset.card_le_card hTQ)]
    have h1 : (T.card : ℝ) ≤ (y ^ ρ) ^ 2 := by
      calc (T.card : ℝ) ≤ y ^ ρ := hsy
        _ = y ^ ρ * 1 := (mul_one _).symm
        _ ≤ y ^ ρ * y ^ ρ := mul_le_mul_of_nonneg_left hyρ1 (by linarith)
        _ = (y ^ ρ) ^ 2 := (sq _).symm
    linarith
  set K := 128 * Real.pi ^ 2 * y ^ ρ * (lg + 1) ^ 2 with hK
  have hlg1 : 0 < lg + 1 := by linarith
  have hKpos : 0 < K := mul_pos (mul_pos (by positivity) (by linarith)) (pow_pos hlg1 2)
  have hηF : (Q₀.card : ℝ) / 2 ≤ K * (η ^ 2 * F.card) := by
    have h1 : (128 * Real.pi ^ 2 * T.card * (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2) ≤ K := by
      have h2 : (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 ≤ (lg + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsy (by positivity)) h2 (by positivity) (by positivity)
    have h3 : 0 ≤ η ^ 2 * (F.card : ℝ) := by positivity
    calc (Q₀.card : ℝ) / 2 ≤ ((Q₀ \ T).card : ℝ) := hΩ
      _ ≤ 128 * Real.pi ^ 2 * T.card * (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 *
            η ^ 2 * F.card := hfar
      _ = (128 * Real.pi ^ 2 * T.card * (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2) *
            (η ^ 2 * F.card) := by ring
      _ ≤ K * (η ^ 2 * F.card) := mul_le_mul_of_nonneg_right h1 h3
  obtain ⟨hμF0, hμFT⟩ := hμmono F hFQ
  have hημ : X₀ ≤ η ^ 2 * μ F := by
    have h1 := hμlow F hFQ
    have hL4 : 0 < 3 * L ^ 4 * Q₀.card := by positivity
    have h2 : 2 * (η ^ 2 * F.card) * T₀ ≤ 3 * L ^ 4 * Q₀.card * (η ^ 2 * μ F) := by
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ η ^ 2 by positivity)
      calc 2 * (η ^ 2 * F.card) * T₀ = η ^ 2 * (2 * F.card * T₀) := by ring
        _ ≤ η ^ 2 * (3 * L ^ 4 * Q₀.card * μ F) := this
        _ = 3 * L ^ 4 * Q₀.card * (η ^ 2 * μ F) := by ring
    have h3 : (Q₀.card : ℝ) / (2 * K) ≤ η ^ 2 * F.card := by
      rw [div_le_iff₀ (by positivity)]
      calc (Q₀.card : ℝ) = 2 * ((Q₀.card : ℝ) / 2) := by ring
        _ ≤ 2 * (K * (η ^ 2 * F.card)) := by linarith
        _ = η ^ 2 * F.card * (2 * K) := by ring
    have h4 : 2 * ((Q₀.card : ℝ) / (2 * K)) * T₀ ≤ 3 * L ^ 4 * Q₀.card * (η ^ 2 * μ F) :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hT₀.le) h2
    have h5 : X₀ * (3 * L ^ 4 * Q₀.card) ≤ 2 * ((Q₀.card : ℝ) / (2 * K)) * T₀ := by
      rw [show 2 * ((Q₀.card : ℝ) / (2 * K)) * T₀ = (Q₀.card : ℝ) * T₀ / K by field_simp]
      rw [le_div_iff₀ hKpos]
      have e : X₀ * (3 * L ^ 4 * Q₀.card) * K =
          (Q₀.card : ℝ) * (X₀ * (384 * Real.pi ^ 2 * L ^ 4 * y ^ ρ * (lg + 1) ^ 2)) := by
        rw [hK]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hX₀ (Nat.cast_nonneg _)
    have h6 := le_trans h5 h4
    rw [mul_comm X₀] at h6
    exact le_of_mul_le_mul_left h6 hL4
  have hη14 : η ^ 2 ≤ 1 / 4 := by
    calc η ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hη0.le hη1 2
      _ = 1 / 4 := by norm_num
  have hX0 : 0 ≤ X₀ := le_trans (by positivity) hNnX
  refine ⟨F, η, hFQ, ?_, ?_, hημ, fun q hq => (Finset.mem_filter.1 hq).2⟩
  · calc X₀ ≤ η ^ 2 * μ F := hημ
      _ ≤ 1 / 4 * μ F := mul_le_mul_of_nonneg_right hη14 hμF0
      _ ≤ μ F := by linarith
  · have hT : X₀ ≤ η ^ 2 * T₀ := le_trans hημ (mul_le_mul_of_nonneg_left hμFT (by positivity))
    have h4 : 4 / (Nn : ℝ) ^ 2 ≤ η ^ 2 := by
      have := le_trans hNnX hT
      exact le_of_mul_le_mul_right this hT₀
    have h1 : (2 / (Nn : ℝ)) ^ 2 ≤ η ^ 2 := by
      rw [div_pow]; norm_num; exact h4
    exact (pow_le_pow_iff_left₀ (by positivity) hη0.le (by norm_num)).1 h1
