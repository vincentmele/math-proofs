/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ShuniaWilliams.discard_lemma`, Prove2Me theorem 0a2c2c62-7e3d-5bda-882f-00a45f162e4e
  https://prove2.me/theorems/0a2c2c62-7e3d-5bda-882f-00a45f162e4e
Statement by vincentmele, published 2026-12-21 12:25 UTC.
Proof used: accepted submission 39a94c5a-6409-422e-be24-626001610304 by vincentmele,
  submitted 2026-12-21 12:56 UTC, accepted 2026-12-21 12:57 UTC;
  its module is `vendor/Proofs/Sol_ShuniaWilliams_discard_lemma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 12:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ShuniaWilliams_discard_lemma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_ShuniaWilliams_discard_lemma

namespace ShuniaWilliams
theorem discard_lemma {G : Type*} [CommGroup G] [Finite G] (D : Subgroup G) (l : List G) :
    ∃ l' : List G, l'.Sublist l ∧ l.length < l'.length + D.index ∧ l'.prod ∈ D := by
  p2m_close @P2MRelease.sol_ShuniaWilliams_discard_lemma
end ShuniaWilliams
