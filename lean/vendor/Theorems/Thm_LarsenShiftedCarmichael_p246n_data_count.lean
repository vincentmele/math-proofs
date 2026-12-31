/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_data_count`, Prove2Me theorem 187c09fa-3df7-5da5-b6b3-40452b511918
  https://prove2.me/theorems/187c09fa-3df7-5da5-b6b3-40452b511918
Statement by vincentmele, published 2026-12-30 04:19 UTC.
Proof used: accepted submission de401c09-f5f2-4eed-ae23-bb3250bd275f by vincentmele,
  submitted 2026-12-30 04:33 UTC, accepted 2026-12-30 04:34 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_data_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_data_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_data_count

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_data_count (s w : ℕ) (hs : 0 < s) (z Y : ℝ) (hz : 0 < z) (hY : 0 ≤ Y) (ℓ₀ : ℕ)
    (S : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ) (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (h𝒴 : ∀ ψ ∈ 𝒴, (∀ ℓ ∈ S ψ, ℓ.Prime ∧ z < ℓ ∧ ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ S ψ, ψ ℓ = 1) ∧
      (S ψ).card ≤ w ∧ ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < Y) :
    ((𝒴.filter fun ψ => ℓ₀ ∈ S ψ).card : ℝ) ≤ (s : ℝ) ^ w * (Y / z) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_data_count

end LarsenShiftedCarmichael
