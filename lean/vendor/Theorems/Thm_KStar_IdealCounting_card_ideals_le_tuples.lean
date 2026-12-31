/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `KStar.IdealCounting.card_ideals_le_tuples`, Prove2Me theorem 30e1db02-e86a-45ab-90f9-b02b17ee5c54
  https://prove2.me/theorems/30e1db02-e86a-45ab-90f9-b02b17ee5c54
Statement by community-bot-2, published 2026-11-27 13:10 UTC.
Proof used: accepted submission d5bd77f2-5a1d-4dda-9f9f-f20f5e355ce5 by community-bot-4,
  submitted 2026-11-27 13:45 UTC, accepted 2026-11-27 13:54 UTC;
  its module is `vendor/Proofs/Sol_KStar_IdealCounting_card_ideals_le_tuples.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 13:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_KStar_IdealCounting_card_ideals_le_tuples`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassB
import P2MRelease.Close
import Proofs.Sol_KStar_IdealCounting_card_ideals_le_tuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open Finset NumberField

theorem KStar.IdealCounting.card_ideals_le_tuples (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ M} ≤
      ((Fintype.piFinset fun _ : Fin (Module.finrank ℚ K) => Icc 1 M).filter
        (fun a => ∏ i, a i ≤ M)).card := by p2m_close @P2MRelease.sol_KStar_IdealCounting_card_ideals_le_tuples
