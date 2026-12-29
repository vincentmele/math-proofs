/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.factor_necessary`, Prove2Me theorem 38196c90-a743-5aeb-9e9a-8e1966192215
  https://prove2.me/theorems/38196c90-a743-5aeb-9e9a-8e1966192215
Statement by vincentmele, published 2026-12-22 20:38 UTC.
Proof used: accepted submission 05552171-cb8f-4522-8497-8a2ab0d077b1 by vincentmele,
  submitted 2026-12-22 21:23 UTC, accepted 2026-12-22 21:24 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_factor_necessary.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_factor_necessary`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_factor_necessary
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem factor_necessary (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : IsABCarmichael a b n)
    (hcop : Nat.Coprime n b.natAbs) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hdvd : m₀ ∣ n) :
    Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
      ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1 := by
  p2m_close @P2MRelease.sol_ABCarmichael_factor_necessary

end ABCarmichael
