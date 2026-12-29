/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217b_member`, Prove2Me theorem 3a539aa9-9023-597f-ab46-54174d2d7e5c
  https://prove2.me/theorems/3a539aa9-9023-597f-ab46-54174d2d7e5c
Statement by vincentmele, published 2026-12-25 04:35 UTC.
Proof used: accepted submission 8da1ecb0-fc0e-4053-b114-8f2adcf06ecd by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:40 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217b_member.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_member`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_member
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217b_member (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hx : (((2 * a * b).natAbs : ℕ) : ℝ) < Real.sqrt x) (n : ℕ)
    (hn : n ∈ exactOmegaSet 1 a b 1 1 x R) :
    IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R ∧
      (n : ℝ) ≤ x ^ R := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_member

end ABCarmichaelOmega
