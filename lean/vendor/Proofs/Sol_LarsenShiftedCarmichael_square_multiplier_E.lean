/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.square_multiplier_E`, Prove2Me theorem 5873dcc0-49e8-566c-a1ed-4fc594d20497
  https://prove2.me/theorems/5873dcc0-49e8-566c-a1ed-4fc594d20497
Submission 99d177ef-c5ab-4e72-9156-979f624189b5 by vincentmele,
  submitted 2026-12-30 18:29 UTC, accepted 2026-12-30 18:30 UTC.
Statement by vincentmele, published 2026-12-30 17:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_square_multiplier_E`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_a
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_b
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_c
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_d

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_square_multiplier_E (a b : ℤ) (ha : a = 1 ∨ a = -1) (hbE : InE b) :
    ∃ P : ℕ, SquareMultiplier a b P := by
  obtain ⟨s, hs, h | h⟩ := hbE
  · rcases ha with rfl | rfl
    · obtain ⟨P, -, hP⟩ := p246j_sqmult_b s hs
      exact ⟨P, h ▸ hP⟩
    · obtain ⟨P, -, hP⟩ := p246j_sqmult_a s hs
      exact ⟨P, h ▸ hP⟩
  · rcases ha with rfl | rfl
    · obtain ⟨p₁, p₂, -, -, -, hP⟩ := p246j_sqmult_d s hs
      exact ⟨p₁ * p₂, h ▸ hP⟩
    · obtain ⟨P, -, hP⟩ := p246j_sqmult_c s hs
      exact ⟨P, h ▸ hP⟩
