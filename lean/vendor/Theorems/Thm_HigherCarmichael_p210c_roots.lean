/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210c_roots`, Prove2Me theorem 9376a88a-75fc-5711-9885-dc4986544a35
  https://prove2.me/theorems/9376a88a-75fc-5711-9885-dc4986544a35
Statement by vincentmele, published 2026-12-24 17:03 UTC.
Proof used: accepted submission ac369b29-96da-4168-94d4-b59aad61c668 by vincentmele,
  submitted 2026-12-24 17:06 UTC, accepted 2026-12-24 17:07 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210c_roots.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210c_roots`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_roots
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_roots (ℓ : ℕ) (hℓ : ℓ.Prime) (f : Polynomial (ZMod ℓ)) (hf : f ≠ 0) (hd : f.natDegree ≤ 4)
    (S : Finset ℕ) (hS : ∀ p ∈ S, f.eval (p : ZMod ℓ) = 0) :
    (S.image (fun p => p % ℓ)).card ≤ 4 := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_roots

end HigherCarmichael
