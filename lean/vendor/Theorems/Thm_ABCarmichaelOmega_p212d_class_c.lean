/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212d_class_c`, Prove2Me theorem 736e4cd4-4325-5dc4-ba29-0f81a6bd9545
  https://prove2.me/theorems/736e4cd4-4325-5dc4-ba29-0f81a6bd9545
Statement by vincentmele, published 2026-12-25 00:34 UTC.
Proof used: accepted submission ee26f218-5624-49de-8c05-264964336628 by vincentmele,
  submitted 2026-12-25 00:48 UTC, accepted 2026-12-25 00:49 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212d_class_c.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_class_c`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_class_c
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_class_c {k : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin k → ℕ) (L : ℕ) [NeZero L]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hcop : ∀ p ∈ P', Nat.Coprime p L)
    (hcopq : ∀ j, Nat.Coprime (qs j) L) (ϑ : DirichletCharacter ℂ L) (θ : ℝ) :
    (1 - 2 * ρ) ^ (P \ P').card *
      ‖(∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2)‖ ≤
      poolWeight P ρ ⟨ϑ.conductor, ϑ.primitiveCharacter⟩ θ *
        ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) *
          phase θ) / 2‖ := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_class_c

end ABCarmichaelOmega
