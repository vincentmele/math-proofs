/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.s_number_properties`, Prove2Me theorem a222efb7-9a73-5177-8adf-3d9b7b1d29c2
  https://prove2.me/theorems/a222efb7-9a73-5177-8adf-3d9b7b1d29c2
Statement by vincentmele, published 2026-12-24 16:49 UTC.
Proof used: accepted submission 99451a6c-6a03-479c-975e-58e7977c33e6 by vincentmele,
  submitted 2026-12-24 20:08 UTC, accepted 2026-12-24 20:09 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_s_number_properties.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_s_number_properties`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_s_number_properties


namespace WilliamsVariants

theorem s_number_properties (n : ℕ) (hn : IsSNumber n) :
    ShuniaWilliams.IsWilliamsNumber n ∧ ShuniaWilliams.IsCarmichael n ∧
    ShuniaWilliams.IsCarmichaelOfOrder 2 n ∧ Odd n.primeFactors.card ∧ IsQTwo n := by
  p2m_close @P2MRelease.sol_WilliamsVariants_s_number_properties

end WilliamsVariants
