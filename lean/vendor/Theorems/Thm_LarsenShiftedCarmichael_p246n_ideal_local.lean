/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_ideal_local`, Prove2Me theorem 90a4ab5a-c8ce-58ae-a4dc-625bff6efc3d
  https://prove2.me/theorems/90a4ab5a-c8ce-58ae-a4dc-625bff6efc3d
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Proof used: accepted submission 288675ea-6457-4cb0-954c-480b9def9633 by vincentmele,
  submitted 2026-12-30 05:02 UTC, accepted 2026-12-30 05:03 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_ideal_local.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_local`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_ideal_local

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246n_ideal_local (K : Type) [Field K] [NumberField K] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ Module.finrank ℚ K ∧
      ∀ k : ℕ, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ ^ k} =
        Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_local

end LarsenShiftedCarmichael
