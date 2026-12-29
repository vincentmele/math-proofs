/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212d_size_orthogonality`, Prove2Me theorem fac7caae-cb48-53e2-a2a6-01336b2d18b1
  https://prove2.me/theorems/fac7caae-cb48-53e2-a2a6-01336b2d18b1
Statement by vincentmele, published 2026-12-25 00:33 UTC.
Proof used: accepted submission a0291cac-01f4-4876-8694-c41e66c5f7af by vincentmele,
  submitted 2026-12-25 00:45 UTC, accepted 2026-12-25 00:46 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212d_size_orthogonality.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_size_orthogonality`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_size_orthogonality
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_size_orthogonality {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (g g' : ℤ) (hgg : ((g * g' : ℤ) : ZMod L) = 1) (R : ℕ) :
    (Nat.totient L : ℂ) * (subsetProductSizeProb P' qs ρ L g R : ℂ) =
      ∑ ϑ : DirichletCharacter ℂ L, ϑ ((g' : ℤ) : ZMod L) *
        ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          if B.card + K.card = R then
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
          else 0 := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_size_orthogonality

end ABCarmichaelOmega
