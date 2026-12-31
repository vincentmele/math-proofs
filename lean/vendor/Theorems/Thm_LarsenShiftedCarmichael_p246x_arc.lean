/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_arc`, Prove2Me theorem ded67b7e-ad1d-5036-ba4b-5a1ec25167ff
  https://prove2.me/theorems/ded67b7e-ad1d-5036-ba4b-5a1ec25167ff
Statement by vincentmele, published 2026-12-30 00:32 UTC.
Proof used: accepted submission dab9f7c3-1027-4087-93b3-9da6a82aadcf by vincentmele,
  submitted 2026-12-30 00:36 UTC, accepted 2026-12-30 00:36 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_arc.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_arc`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_arc

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_arc {G : Type} [CommGroup G] [Fintype G] (ψ : G →* ℂ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∀ g : G, ψ g ^ (Finset.univ.image ψ).card = 1) ∧
    ((Finset.univ.filter fun g : G => ψ g = 1).card * (Finset.univ.image ψ).card = Fintype.card G) ∧
    (∀ N : ℕ, 0 < N → (∀ g : G, ψ g ^ N = 1) → (Finset.univ.image ψ).card ≤ N) ∧
    ((Finset.univ.filter fun g : G => ∃ φ : ℝ, |φ| ≤ θ ∧ ψ g = Complex.exp (φ * Complex.I)).card : ℝ) *
        ((Finset.univ.image ψ).card : ℝ) ≤
      (Fintype.card G : ℝ) * (((Finset.univ.image ψ).card : ℝ) * θ / Real.pi + 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_arc

end LarsenShiftedCarmichael
