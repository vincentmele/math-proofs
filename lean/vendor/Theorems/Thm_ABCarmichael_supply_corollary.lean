/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.supply_corollary`, Prove2Me theorem 57eada38-4cac-5230-a3ab-07430fbec1e9
  https://prove2.me/theorems/57eada38-4cac-5230-a3ab-07430fbec1e9
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Proof used: accepted submission a3b65dba-eb33-4611-9487-f3a88cacca3a by vincentmele,
  submitted 2026-12-23 06:16 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_supply_corollary.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_supply_corollary`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_supply_corollary
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem supply_corollary (α : ℝ) (hα₀ : beta0 < α) (hα₁ : α < 1) :
    (∀ (a : ℤ) (e : ℕ), a ≠ 0 → 1 ≤ e → (Even a ∨ Odd e) → Supply 1 a e α) ∧
    (∀ (c : ℕ) (a : ℤ), 1 ≤ c → a ≠ 0 → IsCoprime (c : ℤ) a →
      Supply c a (a * c).natAbs α) := by
  p2m_close @P2MRelease.sol_ABCarmichael_supply_corollary

end ABCarmichael
