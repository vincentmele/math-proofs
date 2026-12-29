/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186v_psi_bv`, Prove2Me theorem bfc8720d-6b2d-5cd3-a662-f90d34cd2a9d
  https://prove2.me/theorems/bfc8720d-6b2d-5cd3-a662-f90d34cd2a9d
Statement by vincentmele, published 2026-12-23 08:52 UTC.
Proof used: accepted submission da78ec2f-9ed8-454f-9a07-adc1300c03a5 by vincentmele,
  submitted 2026-12-23 09:03 UTC, accepted 2026-12-23 09:06 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186v_psi_bv.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 08:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186v_psi_bv`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186v_psi_bv

namespace ABCarmichael

theorem p186v_psi_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B)⌋₊,
          |ArtinPrimitiveRoots.psiAP X q (a q) - X / q.totient| ≤ C * (X * Real.log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186v_psi_bv

end ABCarmichael
