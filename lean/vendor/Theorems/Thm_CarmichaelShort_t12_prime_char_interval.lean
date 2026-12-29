/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.t12_prime_char_interval`, Prove2Me theorem a641835e-994e-5a21-a0bb-d02ccf3e4d4f
  https://prove2.me/theorems/a641835e-994e-5a21-a0bb-d02ccf3e4d4f
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Proof used: accepted submission c995289e-7927-4ef7-a65b-d5c9adc1bca7 by vincentmele,
  submitted 2026-12-23 05:08 UTC, accepted 2026-12-23 05:09 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_t12_prime_char_interval.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_t12_prime_char_interval`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_t12_prime_char_interval
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_prime_char_interval (hGRH : ABCarmichael.GRHStatement) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_t12_prime_char_interval

end CarmichaelShort
