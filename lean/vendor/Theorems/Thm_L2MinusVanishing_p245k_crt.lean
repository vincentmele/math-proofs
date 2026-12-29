/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245k_crt`, Prove2Me theorem 3223a617-4eb4-523b-9560-03c4a5082ca4
  https://prove2.me/theorems/3223a617-4eb4-523b-9560-03c4a5082ca4
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Proof used: accepted submission e6799f0e-453b-4da9-a987-f3dbd2911d2f by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245k_crt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_crt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245k_crt

namespace L2MinusVanishing

open Classical in
theorem p245k_crt (I : Finset ℕ) (hI : ∀ i ∈ I, 0 < i) (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime i j)
    (A : ℕ → ℕ → Prop) :
    ((Finset.range (∏ i ∈ I, i)).filter (fun c : ℕ => ∀ i ∈ I, A i (c % i))).card =
      ∏ i ∈ I, ((Finset.range i).filter (A i)).card := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_crt

end L2MinusVanishing
