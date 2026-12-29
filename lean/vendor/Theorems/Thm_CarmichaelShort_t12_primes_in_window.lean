/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.t12_primes_in_window`, Prove2Me theorem a7cdfa5d-8a0a-52d4-bec4-c1fcf97ab3e9
  https://prove2.me/theorems/a7cdfa5d-8a0a-52d4-bec4-c1fcf97ab3e9
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Proof used: accepted submission f06490ac-ee11-4878-b00e-0b94bdf599d6 by vincentmele,
  submitted 2026-12-23 05:09 UTC, accepted 2026-12-23 05:11 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_t12_primes_in_window.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_t12_primes_in_window`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_t12_primes_in_window
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_primes_in_window (hGRH : ABCarmichael.GRHStatement) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_t12_primes_in_window

end CarmichaelShort
