/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_8`, Prove2Me theorem b30a6259-47e1-5d8d-bdb7-77b2ef1f2a10
  https://prove2.me/theorems/b30a6259-47e1-5d8d-bdb7-77b2ef1f2a10
Submission 491685d7-8521-40b1-94c7-671cd175d98a by vincentmele,
  submitted 2026-12-30 05:44 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-29 18:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_7
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_8_from_route
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_6_square_multiplier

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ) :=
  thm_1_8_from_route
    (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε =>
      LarsenShiftedCarmichael.thm_1_7 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε)
    (fun q hq a ha h12 g hg hgodd hgsq =>
      lemma_9_6_square_multiplier q hq a ha h12 g hg hgodd hgsq)
    m hm r hr ε hε
