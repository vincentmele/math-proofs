/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.count_of_supply`, Prove2Me theorem 8dcbd8a3-d38a-5635-97b8-def682dbd59b
  https://prove2.me/theorems/8dcbd8a3-d38a-5635-97b8-def682dbd59b
Statement by vincentmele, published 2026-12-25 00:28 UTC.
Proof used: accepted submission d9df5f25-3609-414b-af4d-ffbb77373c3e by vincentmele,
  submitted 2026-12-25 01:11 UTC, accepted 2026-12-25 01:11 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_count_of_supply.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_count_of_supply`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_count_of_supply
open ABCarmichael

namespace ABCarmichaelOmega

theorem count_of_supply (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_count_of_supply

end ABCarmichaelOmega
