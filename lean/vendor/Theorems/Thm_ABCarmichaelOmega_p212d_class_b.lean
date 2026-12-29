/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212d_class_b`, Prove2Me theorem 61b619ce-cc6a-5bd6-85d3-bf284bb67ccd
  https://prove2.me/theorems/61b619ce-cc6a-5bd6-85d3-bf284bb67ccd
Statement by vincentmele, published 2026-12-25 00:34 UTC.
Proof used: accepted submission ac84706c-6efd-4ce8-af15-d3d727ea3313 by vincentmele,
  submitted 2026-12-25 00:47 UTC, accepted 2026-12-25 00:48 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212d_class_b.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_class_b`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_class_b
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_class_b {k : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin k → ℕ) (L : ℕ) [NeZero L]
    (D η ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hLD : (L : ℝ) ≤ D)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (ϑ : DirichletCharacter ℂ L)
    (hnot : (⟨ϑ.conductor, ϑ.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ∉
      ABCarmichael.exceptionalChars P D η) (θ : ℝ) :
    ‖(∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2)‖ ≤
      Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_class_b

end ABCarmichaelOmega
