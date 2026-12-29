/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_crt_sum`, Prove2Me theorem 08b6cf22-e010-5632-a394-330a3acfdaa1
  https://prove2.me/theorems/08b6cf22-e010-5632-a394-330a3acfdaa1
Statement by vincentmele, published 2026-12-27 01:15 UTC.
Proof used: accepted submission 702ae0ca-2c2a-45b2-abe6-f1a96fc59671 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_crt_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_crt_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_crt_sum
open Polynomial

namespace L2MinusVanishing

theorem p245a_crt_sum (n : ℕ) (hn : 0 < n) (H : (↥n.primeFactors → ℕ × ℕ) → ℚ) :
    ∑ x ∈ Finset.range n ×ˢ Finset.range n,
      H (fun p => (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1)) =
    ∑ y ∈ Fintype.piFinset (fun p : ↥n.primeFactors =>
      Finset.range (p.1 ^ n.factorization p.1) ×ˢ Finset.range (p.1 ^ n.factorization p.1)), H y := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_crt_sum

end L2MinusVanishing
