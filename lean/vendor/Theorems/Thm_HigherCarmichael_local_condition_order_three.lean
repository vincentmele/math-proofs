/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.local_condition_order_three`, Prove2Me theorem f37512a9-ee3f-57fc-a48c-b04c9cdf454c
  https://prove2.me/theorems/f37512a9-ee3f-57fc-a48c-b04c9cdf454c
Statement by vincentmele, published 2026-12-24 16:23 UTC.
Proof used: accepted submission 9ac3a69b-ede4-456f-a723-395497c33f64 by vincentmele,
  submitted 2026-12-24 16:58 UTC, accepted 2026-12-24 16:59 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_local_condition_order_three.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_local_condition_order_three`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_local_condition_order_three
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem local_condition_order_three (p : ℕ) (hp : p.Prime) :
    (Nat.lcm (p - 1) (Nat.lcm (p ^ 2 - 1) (p ^ 3 - 1)) = (p + 1) * (p ^ 3 - 1) ∧
      howeModulus 3 p = (p + 1) * (p ^ 3 - 1)) ∧
    (∀ n : ℕ, HoweLocal 3 p n ↔
      ∃ a : ℕ, a < 2 ∧ ∃ b : ℕ, b < 3 ∧ n ≡ p ^ a [MOD p ^ 2 - 1] ∧ n ≡ p ^ b [MOD p ^ 3 - 1]) ∧
    {x : ℕ | x < (p + 1) * (p ^ 3 - 1) ∧ HoweLocal 3 p x}.ncard = 6 ∧
    (∀ t : ℕ, (∀ x : ℕ, HoweLocal 3 p (x + t) ↔ HoweLocal 3 p x) ↔ (p + 1) * (p ^ 3 - 1) ∣ t) := by p2m_close @P2MRelease.sol_HigherCarmichael_local_condition_order_three

end HigherCarmichael
