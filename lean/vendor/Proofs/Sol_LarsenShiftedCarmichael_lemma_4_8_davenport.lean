/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_4_8_davenport`, Prove2Me theorem da468cc0-94f4-59bd-a13f-8f559ec849b9
  https://prove2.me/theorems/da468cc0-94f4-59bd-a13f-8f559ec849b9
Submission 3a735a5c-b523-4401-bbfe-645b224fce7b by vincentmele,
  submitted 2026-12-29 18:58 UTC, accepted 2026-12-29 19:00 UTC.
Statement by vincentmele, published 2026-12-29 18:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_8_davenport`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_HigherCarmichael_davenport_bound
import Theorems.Thm_LarsenShiftedCarmichael_p246e_agp_count

namespace P257E3

/-- Part (i): every sequence of length `n ≥ λ²` has a nonempty subset with product `1`, from the
Banks--Pomerance form of the bound on the Davenport constant. -/
private theorem part_one {A : Type} [CommGroup A] [Fintype A] (lam : ℕ)
    (hA : (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) ≤ (lam : ℝ) ^ 2) :
    ∀ (n : ℕ), lam ^ 2 ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by
  intro n hn s
  apply HigherCarmichael.davenport_bound n _ s
  have hn' : ((lam ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hexp : (0 : ℝ) ≤ (Monoid.exponent A : ℝ) := Nat.cast_nonneg _
  have : (Monoid.exponent A : ℝ) * (1 + Real.log (Fintype.card A)) ≤
      (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) :=
    mul_le_mul_of_nonneg_left (by linarith) hexp
  linarith

end P257E3

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_8_davenport {A : Type} [CommGroup A] [Fintype A] (lam : ℕ) (hlam : 2 ≤ lam)
    (hA : (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) ≤ (lam : ℝ) ^ 2) :
    (∀ (n : ℕ), lam ^ 2 ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) ∧
    (∀ (n : ℕ), 2 * lam ^ 2 ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (lam ^ 2 + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ)) :=
  ⟨P257E3.part_one lam hA,
    LarsenShiftedCarmichael.p246e_agp_count (lam ^ 2) (P257E3.part_one lam hA)⟩
