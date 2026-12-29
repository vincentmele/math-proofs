/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217b_lower`, Prove2Me theorem cb4bcd79-dbb4-5060-92db-55c0d8cb0be6
  https://prove2.me/theorems/cb4bcd79-dbb4-5060-92db-55c0d8cb0be6
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Proof used: accepted submission b0724525-e70b-46eb-9635-1f622d3c641e by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217b_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_lower

namespace ABCarmichaelOmega

theorem p217b_lower (n k : ℕ) (hsq : Squarefree n) (hk : n.primeFactors.card = k) :
    ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_lower

end ABCarmichaelOmega
