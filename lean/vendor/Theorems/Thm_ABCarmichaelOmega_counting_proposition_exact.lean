/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.counting_proposition_exact`, Prove2Me theorem a6ea7f35-feaf-5085-b7fc-b4fed1a4dffd
  https://prove2.me/theorems/a6ea7f35-feaf-5085-b7fc-b4fed1a4dffd
Statement by vincentmele, published 2026-12-25 00:27 UTC.
Proof used: accepted submission 8daed520-252d-4dec-b78b-835b57d42e61 by vincentmele,
  submitted 2026-12-25 01:09 UTC, accepted 2026-12-25 01:11 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_counting_proposition_exact.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_counting_proposition_exact`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_counting_proposition_exact
open ABCarmichael

namespace ABCarmichaelOmega

theorem counting_proposition_exact (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℕ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
        ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ (R : ℝ) ^ ((R : ℝ) / α) ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, (B₀ : ℝ) < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_counting_proposition_exact

end ABCarmichaelOmega
