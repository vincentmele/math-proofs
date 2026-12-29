/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.grh_prime_sum_twisted`, Prove2Me theorem e52614f9-3836-508b-a10d-c1bec67c1645
  https://prove2.me/theorems/e52614f9-3836-508b-a10d-c1bec67c1645
Statement by vincentmele, published 2026-12-22 21:23 UTC.
Proof used: accepted submission eb103b0a-0ac1-469f-b0c1-45581494ef7f by vincentmele,
  submitted 2026-12-23 06:26 UTC, accepted 2026-12-23 06:27 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_grh_prime_sum_twisted.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_grh_prime_sum_twisted`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_grh_prime_sum_twisted
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem grh_prime_sum_twisted (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_grh_prime_sum_twisted

end CarmichaelShort
