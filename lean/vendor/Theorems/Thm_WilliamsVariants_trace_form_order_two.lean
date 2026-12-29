/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.trace_form_order_two`, Prove2Me theorem b1ffbe75-eb67-5783-8cae-1e532d9ea5fd
  https://prove2.me/theorems/b1ffbe75-eb67-5783-8cae-1e532d9ea5fd
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Proof used: accepted submission 60a523b7-fbd4-453b-bb7f-a9fc58bc5cdd by vincentmele,
  submitted 2026-12-24 19:34 UTC, accepted 2026-12-24 19:35 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_trace_form_order_two.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_trace_form_order_two`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_trace_form_order_two


namespace WilliamsVariants

theorem trace_form_order_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) ↔
    (n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_trace_form_order_two

end WilliamsVariants
