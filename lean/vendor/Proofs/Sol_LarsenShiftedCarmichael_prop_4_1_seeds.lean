/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.prop_4_1_seeds`, Prove2Me theorem 17a8dc51-d488-57c4-b1e2-225e5b5c6e2a
  https://prove2.me/theorems/17a8dc51-d488-57c4-b1e2-225e5b5c6e2a
Submission 72f5eb7c-39a3-4e5e-8622-6b49ac348ff0 by vincentmele,
  submitted 2026-12-30 05:49 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-26 22:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_4_1_seeds`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_general

/-! Proposition 4.1 with exponent `1/108`: `p246f_general` asks only that `ℓ₀` be even when `a = −1`, which follows
from `ℓ₀ ≡ 2 (mod 4)`; the hypothesis `4 ∤ ℓ₀` of `SeedProperty` is not used. -/

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_4_1_seeds : SeedProperty (1 / 108) := by
  intro a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE hq₀ hq₀e ha₀ ha₀' hℓ₀ _h4 hpar ε hε
  have hpar' : a = -1 → Even ℓ₀ := fun h => by
    have h2 := hpar h
    rw [Nat.even_iff]
    omega
  exact LarsenShiftedCarmichael.p246f_general a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE hq₀ hq₀e ha₀ ha₀' hℓ₀
    hpar' ε hε
