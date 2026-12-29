/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217b_exists`, Prove2Me theorem 46207180-73b3-5f62-b27f-4f75a2c70e38
  https://prove2.me/theorems/46207180-73b3-5f62-b27f-4f75a2c70e38
Statement by vincentmele, published 2026-12-25 04:35 UTC.
Proof used: accepted submission 28315b19-8947-45e7-be4a-dd77308e7756 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217b_exists.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_exists`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_exists
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217b_exists (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = k ∧
        (n : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_exists

end ABCarmichaelOmega
