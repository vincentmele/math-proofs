/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_amplify`, Prove2Me theorem c77ca09e-4e4e-59f0-9165-179acd4906e4
  https://prove2.me/theorems/c77ca09e-4e4e-59f0-9165-179acd4906e4
Statement by vincentmele, published 2026-12-30 04:19 UTC.
Proof used: accepted submission 0e62b871-5d29-433f-a594-f0f31b519813 by vincentmele,
  submitted 2026-12-30 04:51 UTC, accepted 2026-12-30 04:54 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_amplify.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_amplify`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_amplify

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_amplify (s n w : ℕ) (hn : 0 < n) (X D : ℝ) (hnD : 4 * (n : ℝ) ≤ D)
    (P : Finset ℕ) (S : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ)
    (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (h𝒴 : ∀ ψ ∈ 𝒴, (∀ ℓ ∈ S ψ, ℓ.Prime ∧ ψ ℓ ≠ 1 ∧ ψ ℓ ^ s = 1 ∧ ∀ p ∈ P, ¬ ℓ ∣ p) ∧
      (∀ ℓ ∉ S ψ, ψ ℓ = 1) ∧ (S ψ).card ≤ w ∧ ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < 2 * X ∧
      ∃ z : ℂ, D * ((P.filter fun p => ∏ ℓ ∈ S ψ, ψ ℓ (p : ZMod ℓ) ≠ z).card : ℝ) < P.card)
    (hcross : ∀ ℓ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card) :
    ∃ Z : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ),
      ((𝒴.card : ℝ) / 2) ^ n ≤ (Z.card : ℝ) * (n : ℝ) ^ (n * w) ∧
      ∀ Ψ ∈ Z, ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime ∧ Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ T, Ψ ℓ = 1) ∧
        ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ (2 * X) ^ n ∧
        (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_amplify

end LarsenShiftedCarmichael
