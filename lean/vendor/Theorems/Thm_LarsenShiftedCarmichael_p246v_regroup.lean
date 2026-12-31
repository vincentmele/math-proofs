/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_regroup`, Prove2Me theorem e5a1653c-4e96-5343-b683-02999d0a3aac
  https://prove2.me/theorems/e5a1653c-4e96-5343-b683-02999d0a3aac
Statement by vincentmele, published 2026-12-29 21:18 UTC.
Proof used: accepted submission 11819e29-8e1d-41ba-9346-4a7e02a36fd4 by vincentmele,
  submitted 2026-12-29 21:18 UTC, accepted 2026-12-29 21:19 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_regroup.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_regroup`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_regroup

namespace LarsenShiftedCarmichael

open Classical in
theorem p246v_regroup (S : Finset ℕ) (Q : ℕ) (hS : ∀ q ∈ S, 1 ≤ q ∧ q ≤ Q)
    (f : (n : ℕ) → DirichletCharacter ℂ n → ℝ) (hf : ∀ n χ, 0 ≤ f n χ) :
    ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter ≤
      ∑ q₁ ∈ Finset.Icc 1 Q,
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive), f q₁ χ) *
          ∑ q ∈ S.filter (fun q => q₁ ∣ q), (1 / (Nat.totient q : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_regroup

end LarsenShiftedCarmichael
