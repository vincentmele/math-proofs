/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212d_size_integral`, Prove2Me theorem 9e516cda-fdb1-5c5a-bdc1-b95744fb1377
  https://prove2.me/theorems/9e516cda-fdb1-5c5a-bdc1-b95744fb1377
Statement by vincentmele, published 2026-12-25 00:33 UTC.
Proof used: accepted submission 91f62644-7a7a-4a64-8a18-5d82629b7637 by vincentmele,
  submitted 2026-12-25 00:45 UTC, accepted 2026-12-25 00:45 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212d_size_integral.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_size_integral`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_size_integral
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_size_integral {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ)
    (ϑ : DirichletCharacter ℂ L) (R : ℕ) :
    (∫ θ in (0 : ℝ)..1, phase (-(R : ℝ) * θ) *
        ((∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2))) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        if B.card + K.card = R then
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
        else 0 := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_size_integral

end ABCarmichaelOmega
