/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.mertens_prime_reciprocals`, Prove2Me theorem 4d30bcc4-4fed-4f27-8016-77311a1cb137
  https://prove2.me/theorems/4d30bcc4-4fed-4f27-8016-77311a1cb137
Statement by dbenbenn, published 2026-10-08 09:27 UTC.
Proof used: accepted submission 380347dd-eb82-4ebf-be56-9334e9af5334 by dbenbenn,
  submitted 2026-10-08 09:30 UTC, accepted 2026-10-08 09:31 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_mertens_prime_reciprocals.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 09:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_mertens_prime_reciprocals`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_mertens_prime_reciprocals

namespace ArtinPrimitiveRoots

open Real Filter Topology

theorem mertens_prime_reciprocals (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x ^ β⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ x ^ α < p), (1 : ℝ) / p) atTop (𝓝 (log (β / α))) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_mertens_prime_reciprocals

end ArtinPrimitiveRoots
