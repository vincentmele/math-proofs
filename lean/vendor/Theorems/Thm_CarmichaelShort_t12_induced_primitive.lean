/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.t12_induced_primitive`, Prove2Me theorem 98573446-419b-55a8-bed1-db5bd8d838f0
  https://prove2.me/theorems/98573446-419b-55a8-bed1-db5bd8d838f0
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Proof used: accepted submission d3619bb8-7400-4caa-8855-47192743034c by vincentmele,
  submitted 2026-12-23 05:11 UTC, accepted 2026-12-23 05:11 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_t12_induced_primitive.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_t12_induced_primitive`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_t12_induced_primitive
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_induced_primitive (Q : ℕ) [NeZero Q] :
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_t12_induced_primitive

end CarmichaelShort
