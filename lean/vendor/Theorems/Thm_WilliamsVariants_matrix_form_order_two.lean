/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.matrix_form_order_two`, Prove2Me theorem f67595c0-34d1-51c0-a2fb-c335a3789f7d
  https://prove2.me/theorems/f67595c0-34d1-51c0-a2fb-c335a3789f7d
Statement by vincentmele, published 2026-12-24 16:53 UTC.
Proof used: accepted submission 176e0362-e4f4-4bc4-b5d8-43d9f1495cb3 by vincentmele,
  submitted 2026-12-24 19:33 UTC, accepted 2026-12-24 19:34 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_matrix_form_order_two.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:53 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_matrix_form_order_two`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_matrix_form_order_two


namespace WilliamsVariants

theorem matrix_form_order_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A ^ n).charpoly).map (Int.castRingHom (ZMod n)) = (A.charpoly).map (Int.castRingHom (ZMod n))) ↔
    (n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_matrix_form_order_two

end WilliamsVariants
