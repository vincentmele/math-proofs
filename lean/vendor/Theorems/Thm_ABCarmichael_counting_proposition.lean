/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.counting_proposition`, Prove2Me theorem ed65fcc6-708e-5ae2-a553-23e299fe6a08
  https://prove2.me/theorems/ed65fcc6-708e-5ae2-a553-23e299fe6a08
Statement by vincentmele, published 2026-12-22 20:39 UTC.
Proof used: accepted submission ea07ae11-f5b2-453d-96ad-a5de4b51aed5 by vincentmele,
  submitted 2026-12-23 05:03 UTC, accepted 2026-12-23 05:27 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_counting_proposition.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_counting_proposition`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_counting_proposition
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem counting_proposition (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_counting_proposition

end ABCarmichael
