/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186ct_bsum_filter`, Prove2Me theorem 8ce171d9-b416-5783-8459-2148ab264e6f
  https://prove2.me/theorems/8ce171d9-b416-5783-8459-2148ab264e6f
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Proof used: accepted submission 2ae476f9-41b2-4c3b-ae7f-dfea8d14c72e by vincentmele,
  submitted 2026-12-23 07:10 UTC, accepted 2026-12-23 07:11 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186ct_bsum_filter.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186ct_bsum_filter`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_Sieve_Selberg_defs
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_bsum_filter
open Real Filter
open scoped Topology
open scoped ArithmeticFunction.zeta

namespace ABCarmichael

theorem p186ct_bsum_filter (q : ℕ) (s : SelbergSieve)
    (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ^ 2 ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes) :
    SelbergSieve.selbergBoundingSum s ≥
      ∑ m ∈ (Finset.Icc 1 ⌊Real.sqrt s.level⌋₊).filter (fun m : ℕ => Nat.Coprime m q),
        (1 / (m : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_bsum_filter

end ABCarmichael
