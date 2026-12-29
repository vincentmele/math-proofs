/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212d_size_orthogonality`, Prove2Me theorem fac7caae-cb48-53e2-a2a6-01336b2d18b1
  https://prove2.me/theorems/fac7caae-cb48-53e2-a2a6-01336b2d18b1
Submission a0291cac-01f4-4876-8694-c41e66c5f7af by vincentmele,
  submitted 2026-12-25 00:45 UTC, accepted 2026-12-25 00:46 UTC.
Statement by vincentmele, published 2026-12-25 00:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212d_size_orthogonality`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212d_size_orthogonality {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (g g' : ℤ) (hgg : ((g * g' : ℤ) : ZMod L) = 1) (R : ℕ) :
    (Nat.totient L : ℂ) * (ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L g R : ℂ) =
      ∑ ϑ : DirichletCharacter ℂ L, ϑ ((g' : ℤ) : ZMod L) *
        ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          if B.card + K.card = R then
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
          else 0 := by
  classical
  have key : ∀ (n : ℕ), (((n : ℕ) : ZMod L) = (g : ZMod L)) ↔
      ((g' : ZMod L) * (n : ZMod L) = 1) := by
    intro n
    have hgg' : (g : ZMod L) * (g' : ZMod L) = 1 := by exact_mod_cast hgg
    constructor
    · intro h; rw [h, mul_comm]; exact hgg'
    · intro h
      calc (n : ZMod L) = (g : ZMod L) * ((g' : ZMod L) * (n : ZMod L)) := by
            rw [← mul_assoc, hgg', one_mul]
        _ = g := by rw [h, mul_one]
  have hsum : ∀ n : ℕ, ∑ ϑ : DirichletCharacter ℂ L, ϑ (g' : ZMod L) * ϑ (n : ZMod L) =
      if ((n : ℕ) : ZMod L) = (g : ZMod L) then (Nat.totient L : ℂ) else 0 := by
    intro n
    have := DirichletCharacter.sum_characters_eq ℂ ((g' : ZMod L) * (n : ZMod L))
    simp only [map_mul] at this
    rw [this]
    simp only [key n]
  have h1 : ∀ (B : Finset ℕ) (K : Finset (Fin k)),
      (Nat.totient L : ℂ) * ((if ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod L) = (g : ZMod L)) ∧
          B.card + K.card = R then
          ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0 : ℝ) : ℂ) =
        ∑ ϑ : DirichletCharacter ℂ L, ϑ (g' : ZMod L) *
          (if B.card + K.card = R then
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod L)
           else 0) := by
    intro B K
    by_cases hs : B.card + K.card = R
    · simp only [and_iff_left hs, if_pos hs]
      have e : ∀ ϑ : DirichletCharacter ℂ L, ϑ (g' : ZMod L) *
            (((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod L)) =
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              (ϑ (g' : ZMod L) * ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod L)) :=
        fun ϑ => by ring
      simp_rw [e]
      rw [← Finset.mul_sum, hsum]
      split_ifs <;> simp [mul_comm]
    · simp [hs]
  have hR : ∑ ϑ : DirichletCharacter ℂ L, ϑ ((g' : ℤ) : ZMod L) *
        ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if B.card + K.card = R then
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
           else 0) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        ∑ ϑ : DirichletCharacter ℂ L, ϑ (g' : ZMod L) *
          (if B.card + K.card = R then
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod L)
           else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm]
  rw [hR]
  unfold ABCarmichaelOmega.subsetProductSizeProb
  simp only [Complex.ofReal_sum, Finset.mul_sum, h1]
