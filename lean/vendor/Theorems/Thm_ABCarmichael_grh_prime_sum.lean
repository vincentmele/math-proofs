/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.grh_prime_sum`, Prove2Me theorem 1a54d1ee-c1f9-53ea-9031-a65697c5626f
  https://prove2.me/theorems/1a54d1ee-c1f9-53ea-9031-a65697c5626f
Statement by vincentmele, published 2026-12-22 20:38 UTC.
Proof used: accepted submission a05bb3ee-d3ce-48cc-b9b1-84ebedb174df by vincentmele,
  submitted 2026-12-23 01:38 UTC, accepted 2026-12-23 01:44 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_grh_prime_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_grh_prime_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_grh_prime_sum
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem grh_prime_sum (hGRH : GRHStatement) (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q)) -
          (if χ = 1 then (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q) := by
  p2m_close @P2MRelease.sol_ABCarmichael_grh_prime_sum

end ABCarmichael
