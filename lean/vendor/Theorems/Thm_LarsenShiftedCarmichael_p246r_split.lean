/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_split`, Prove2Me theorem 349e0d35-c7ed-5902-9719-bcee213fa77b
  https://prove2.me/theorems/349e0d35-c7ed-5902-9719-bcee213fa77b
Statement by vincentmele, published 2026-12-30 00:46 UTC.
Proof used: accepted submission a890cad8-0d95-4816-8cdb-81066db4f863 by vincentmele,
  submitted 2026-12-30 01:03 UTC, accepted 2026-12-30 01:05 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_split.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_split`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_split

namespace LarsenShiftedCarmichael

theorem p246r_split (Q : Finset ℕ) (A : ℕ → Finset ℕ) (ℓ D : ℕ) (hℓ : 1 ≤ ℓ)
    (hA : ∀ q ∈ Q, (A q).card = ℓ) (hD : ∀ g, (Q.filter fun q => g ∈ A q).card ≤ D)
    (τ : Type) [Fintype τ] (G : τ → Finset ℕ) (hG : ∀ i, G i ⊆ Q)
    (hsum : 2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) +
      ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) < 1) :
    ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ Q ∧ Q₂ ⊆ Q ∧ Disjoint Q₁ Q₂ ∧
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Disjoint (A q₁) (A q₂)) ∧
      (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₁.card ∧ (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₂.card ∧
      ∀ i, ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Q₁).card : ℝ) ∧
        ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Q₂).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_split

end LarsenShiftedCarmichael
