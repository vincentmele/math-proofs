/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_lc_compat`, Prove2Me theorem cacad798-b7ec-5bca-8994-7d77f265ec2a
  https://prove2.me/theorems/cacad798-b7ec-5bca-8994-7d77f265ec2a
Submission dad768a6-ef0a-4ee2-af57-33afc573a3a2 by vincentmele,
  submitted 2026-12-30 19:53 UTC, accepted 2026-12-30 19:54 UTC.
Statement by vincentmele, published 2026-12-30 19:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_compat`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_thm_lc_from_route
import Theorems.Thm_LarsenShiftedCarmichael_lemma_lc_square_multiplier

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_compat (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ) :=
  thm_lc_from_route lemma_lc_square_multiplier m hm r hr ε hε
