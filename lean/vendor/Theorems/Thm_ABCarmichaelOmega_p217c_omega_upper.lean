/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217c_omega_upper`, Prove2Me theorem 261e5b56-d693-586f-bdbe-27c83a74b4ce
  https://prove2.me/theorems/261e5b56-d693-586f-bdbe-27c83a74b4ce
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Proof used: accepted submission 8bc2dd60-b9a0-4b49-bf08-eef417652225 by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217c_omega_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217c_omega_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217c_omega_upper
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217c_omega_upper (X : ℝ) (hX : 0 ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) * (k.factorial : ℝ) ≤
      X * (∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) ^ k := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217c_omega_upper

end ABCarmichaelOmega
