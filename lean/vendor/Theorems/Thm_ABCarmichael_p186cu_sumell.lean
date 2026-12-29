/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_sumell`, Prove2Me theorem 33205782-eced-55ec-a2c0-ecd3f1a09d68
  https://prove2.me/theorems/33205782-eced-55ec-a2c0-ecd3f1a09d68
Statement by vincentmele, published 2026-12-23 07:50 UTC.
Proof used: accepted submission 4c8e488d-8b7d-48a0-b73d-1935033ffdc0 by vincentmele,
  submitted 2026-12-23 07:56 UTC, accepted 2026-12-23 07:57 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_sumell.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_sumell`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_sumell
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_sumell (Ls : Finset ℕ) (x β e₀ A σ Cd C₁ ζ lam : ℝ) (W : ℕ → ℝ)
    (hLs : ∀ ℓ ∈ Ls, ℓ.Prime ∧ x ^ β < ℓ) (hβ1 : 0 < x ^ β - 1)
    (hAσ : 0 ≤ A + σ) (hCd : 0 ≤ Cd) (hζ : 0 ≤ ζ) (hC₁ : 0 ≤ C₁) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hW : ∀ ℓ ∈ Ls, W ℓ ≤ 1 / ((ℓ : ℝ) - 1) *
      ((x + 1) * (if (ℓ : ℝ) ≤ x ^ e₀ then A + σ else Cd) + ζ * (C₁ * lam))) :
    ∑ ℓ ∈ Ls, W ℓ ≤ (1 + 1 / (x ^ β - 1)) *
      (((x + 1) * (A + σ) + ζ * (C₁ * lam)) * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) +
        (x + 1) * Cd * (∑ ℓ ∈ Ls.filter (fun ℓ : ℕ => x ^ e₀ < ℓ), (1 : ℝ) / ℓ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_sumell

end ABCarmichael
