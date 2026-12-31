/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_localize`, Prove2Me theorem ec80fae4-f4d8-547e-892c-7633572ca199
  https://prove2.me/theorems/ec80fae4-f4d8-547e-892c-7633572ca199
Statement by vincentmele, published 2026-12-30 04:18 UTC.
Proof used: accepted submission 9b73f691-3c7d-414c-b417-a22a738a95a8 by vincentmele,
  submitted 2026-12-30 04:24 UTC, accepted 2026-12-30 04:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_localize.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_localize`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_localize

namespace LarsenShiftedCarmichael

theorem p246n_localize (k r : ℕ) (hk : 0 < k) (hr : r.Prime) (hrk : ¬ r ∣ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ^ r = 1) :
    ∃ (S : Finset ℕ) (ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ), S ⊆ k.primeFactors ∧
      (∀ ℓ ∈ S, ψ ℓ ≠ 1 ∧ ψ ℓ ^ r = 1) ∧ (∀ ℓ ∉ S, ψ ℓ = 1) ∧
      ∀ n : ℕ, n.Coprime k → χ (n : ZMod k) = ∏ ℓ ∈ S, ψ ℓ (n : ZMod ℓ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_localize

end LarsenShiftedCarmichael
