/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_deg_one`, Prove2Me theorem 82e67172-2402-5e03-be29-45fb50420eb0
  https://prove2.me/theorems/82e67172-2402-5e03-be29-45fb50420eb0
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Proof used: accepted submission ee0a900a-495e-458c-a0b7-602a9c5aad4e by vincentmele,
  submitted 2026-12-30 05:05 UTC, accepted 2026-12-30 05:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_deg_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_deg_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_deg_one

namespace LarsenShiftedCarmichael

open NumberField Polynomial in
theorem p246n_deg_one (s m ℓ : ℕ) (hℓ : ℓ.Prime) (hℓsm : ¬ ℓ ∣ s * m)
    (hirr : Irreducible (X ^ s - C (m : ℚ))) (F : Type) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = s) (α : F) (hα : α ^ s = m) :
    Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = ℓ} = Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_deg_one

end LarsenShiftedCarmichael
