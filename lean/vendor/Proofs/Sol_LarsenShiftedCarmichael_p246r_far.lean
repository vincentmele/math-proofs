/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_far`, Prove2Me theorem ee6e6ca6-9178-50d1-bf85-f335e4a6cd16
  https://prove2.me/theorems/ee6e6ca6-9178-50d1-bf85-f335e4a6cd16
Submission 919c3ccb-63c3-4658-a49b-bb898fdf9535 by vincentmele,
  submitted 2026-12-30 01:10 UTC, accepted 2026-12-30 01:12 UTC.
Statement by vincentmele, published 2026-12-30 00:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_far`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_7_3_dyadic
import Theorems.Thm_LarsenShiftedCarmichael_p246r_lemma_7_4

/-!
# Far sets (Step 1 of the proof of Proposition 7.6)

For a typical `(T, χ)` and a real `β`, Lemma 7.4 gives the mean square `V ≥ 1/(8π² s)` of
`v_q = ‖β_q - β‖` over `Ω = Q₀ \ T`, and Lemma 7.3 a dyadic `η = 2^{-j} ≤ 1/2` with
`|{q ∈ Ω : v_q ≥ η}| η² ≥ |Ω| V/(16 J²)`, `J = ⌈log₄(2/V)⌉ ≤ log₄(16π² s) + 1`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_far (Q₀ T : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (hT : T ⊆ Q₀) (hs : 1 ≤ T.card)
    (hN : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ((Q₀ \ T).card : ℝ) ≤ 128 * Real.pi ^ 2 * T.card *
        (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 * η ^ 2 *
        (((Q₀ \ T).filter fun q : ℕ => η ≤
          distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β)).card : ℝ) := by
  classical
  set Ω := Q₀ \ T with hΩ
  set v : ℕ → ℝ := fun q => distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β)
    with hv
  have hv01 : ∀ q ∈ Ω, 0 ≤ v q ∧ v q ≤ 1 / 2 := fun q _ =>
    ⟨abs_nonneg _, abs_sub_round _⟩
  have h74 := p246r_lemma_7_4 Q₀ T hQ hT hs hN χ htyp β
  have hΩcard : Ω.card = Q₀.card - T.card := Finset.card_sdiff_of_subset hT
  have hΩpos : 1 ≤ Ω.card := by
    rw [hΩcard]
    have : T.card + 1 ≤ 4 * T.card ^ 2 + 2 * T.card := by nlinarith
    omega
  have hΩr : (0 : ℝ) < Ω.card := by exact_mod_cast hΩpos
  have hs0 : (0 : ℝ) < T.card := by exact_mod_cast hs
  have hpi : 0 < Real.pi ^ 2 := by positivity
  set V := (∑ q ∈ Ω, v q ^ 2) / Ω.card with hV
  have hVlow : 1 / (8 * Real.pi ^ 2 * T.card) ≤ V := by
    rw [hV, div_le_div_iff₀ (by positivity) hΩr, one_mul]
    have : (Ω.card : ℝ) ≤ 8 * Real.pi ^ 2 * T.card * ∑ q ∈ Ω, v q ^ 2 := h74
    linarith
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hVle : V ≤ 1 / 4 := by
    rw [hV, div_le_iff₀ hΩr]
    calc ∑ q ∈ Ω, v q ^ 2 ≤ ∑ q ∈ Ω, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (hv01 q hq).1 (hv01 q hq).2 2
      _ = 1 / 4 * Ω.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  set J := ⌈Real.logb 4 (2 / V)⌉₊ with hJ
  obtain ⟨j, hj1, hjJ, hjb⟩ := lemma_7_3_dyadic Ω v hv01 V rfl hVpos J rfl
  set η : ℝ := (1 / 2) ^ j with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    rw [hη]
    calc ((1 : ℝ) / 2) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
      _ = 1 / 2 := pow_one _
  refine ⟨η, hη0, hη1, ?_⟩
  set F := Ω.filter fun q => η ≤ v q with hF
  -- J ≤ log₄(16π² s) + 1
  have hlogpos : 0 ≤ Real.logb 4 (2 / V) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hVpos]; linarith
  have hJle : (J : ℝ) ≤ Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1 := by
    have h1 : (J : ℝ) < Real.logb 4 (2 / V) + 1 := Nat.ceil_lt_add_one hlogpos
    have h2 : Real.logb 4 (2 / V) ≤ Real.logb 4 (16 * Real.pi ^ 2 * T.card) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [div_le_iff₀ hVpos]
      have := mul_le_mul_of_nonneg_left hVlow (show (0 : ℝ) ≤ 16 * Real.pi ^ 2 * T.card by positivity)
      have e : 16 * Real.pi ^ 2 * T.card * (1 / (8 * Real.pi ^ 2 * T.card)) = 2 := by
        field_simp; ring
      linarith
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast le_trans hj1 hjJ
  have hJsq : (J : ℝ) ^ 2 ≤ (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hJle 2
  -- combine
  have hb : V * Ω.card ≤ 16 * J ^ 2 * (F.card * η ^ 2) := by
    have h := hjb
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (J : ℝ) ^ 2)] at h
    have e : (F.card : ℝ) / Ω.card * η ^ 2 * (16 * J ^ 2) * Ω.card = 16 * J ^ 2 * (F.card * η ^ 2) := by
      field_simp
    calc V * Ω.card ≤ (F.card : ℝ) / Ω.card * η ^ 2 * (16 * J ^ 2) * Ω.card :=
          mul_le_mul_of_nonneg_right h hΩr.le
      _ = _ := e
  have hF0 : (0 : ℝ) ≤ F.card * η ^ 2 := by positivity
  have h1 : 1 ≤ 8 * Real.pi ^ 2 * T.card * V := by
    have := mul_le_mul_of_nonneg_left hVlow (show (0 : ℝ) ≤ 8 * Real.pi ^ 2 * T.card by positivity)
    rwa [mul_one_div_cancel (by positivity)] at this
  calc (Ω.card : ℝ) = 1 * Ω.card := (one_mul _).symm
    _ ≤ (8 * Real.pi ^ 2 * T.card * V) * Ω.card := mul_le_mul_of_nonneg_right h1 hΩr.le
    _ = 8 * Real.pi ^ 2 * T.card * (V * Ω.card) := by ring
    _ ≤ 8 * Real.pi ^ 2 * T.card * (16 * J ^ 2 * (F.card * η ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 8 * Real.pi ^ 2 * T.card * (16 * (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 *
          (F.card * η ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hF0
    _ = 128 * Real.pi ^ 2 * T.card * (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 * η ^ 2 *
          (F.card : ℝ) := by ring
