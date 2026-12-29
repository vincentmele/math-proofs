/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.bombieri_vinogradov`, Prove2Me theorem 32c69cbe-d8b2-53e2-a695-00a1308241f7
  https://prove2.me/theorems/32c69cbe-d8b2-53e2-a695-00a1308241f7
Statement by vincentmele, published 2026-12-22 20:40 UTC.
Proof used: accepted submission 5632672e-3287-48c4-9d6d-58549a386b8b by vincentmele,
  submitted 2026-12-23 09:06 UTC, accepted 2026-12-23 09:07 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_bombieri_vinogradov.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_bombieri_vinogradov`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_bombieri_vinogradov
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem bombieri_vinogradov (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(((Finset.range (⌊y q⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
              (∫ t in (2 : ℝ)..(y q), 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A := by
  p2m_close @P2MRelease.sol_ABCarmichael_bombieri_vinogradov

end ABCarmichael
