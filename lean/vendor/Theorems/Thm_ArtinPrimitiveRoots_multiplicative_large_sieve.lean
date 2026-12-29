/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.multiplicative_large_sieve`, Prove2Me theorem bca6f0b1-35e1-4320-ac57-776fa37ee430
  https://prove2.me/theorems/bca6f0b1-35e1-4320-ac57-776fa37ee430
Statement by dbenbenn, published 2026-10-08 16:44 UTC.
Proof used: accepted submission 1000a438-323f-412a-9300-1eaf8c3fe01e by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 16:46 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_multiplicative_large_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_multiplicative_large_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_multiplicative_large_sieve

namespace ArtinPrimitiveRoots

open Finset

theorem multiplicative_large_sieve (R K H : ℕ) (hR : 1 ≤ R) (a : ℕ → ℂ) :
    ∑ d ∈ Icc 1 R, ((d : ℝ) / d.totient) *
        ∑ χ ∈ primChars d, ‖∑ n ∈ Ioc K (K + H), a n * χ n‖ ^ 2
      ≤ (2 * (R : ℝ) ^ 2 + 13 * H) * ∑ n ∈ Ioc K (K + H), ‖a n‖ ^ 2 := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_multiplicative_large_sieve

end ArtinPrimitiveRoots
