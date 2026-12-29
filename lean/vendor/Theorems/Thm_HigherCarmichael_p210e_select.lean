/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210e_select`, Prove2Me theorem a4a2a08c-6464-579c-a95c-fd77aef0183c
  https://prove2.me/theorems/a4a2a08c-6464-579c-a95c-fd77aef0183c
Statement by vincentmele, published 2026-12-24 17:08 UTC.
Proof used: accepted submission ec6fb2bd-0951-46fa-8a36-3e79a326605e by vincentmele,
  submitted 2026-12-24 17:08 UTC, accepted 2026-12-24 17:09 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210e_select.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210e_select`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210e_select

namespace HigherCarmichael

theorem p210e_select
    {G : Type*} [CommGroup G] [Fintype G]
    {P : Type*} [Fintype P] [DecidableEq P]
    (a : P → G) {H : Subgroup G} (ha : ∀ p, a p ∈ H)
    (X δ r0 : ℝ) (hXpos : 0 < X) (hδ : 0 < δ) (hr0 : 0 ≤ r0)
    (hcpos : 0 < 1 - (Real.pi / 2) * r0)
    (K : ℕ) (hKpos : 0 < K)
    (hKle : (K : ℝ) ≤ r0 * X ^ δ / (2 * Real.pi))
    (hNpos : 0 < Fintype.card P)
    (hret : (1 / 2 : ℝ) ≤ (1 - (Real.pi / 2) * r0) ^ (Nat.log2 K + 1))
    (hindex : ∀ T : Finset P, (Fintype.card P : ℝ) / 2 ≤ (T.card : ℝ) →
      (Subgroup.closure (a '' (T : Set P))).relIndex H ≤ K)
    (hUbound : ∀ T : Finset P, (Fintype.card P : ℝ) / 2 ≤ (T.card : ℝ) →
      Nat.card {φ : AddChar (Additive ↥(Subgroup.closure (a '' (T : Set P)))) ℂ //
        (∑ p ∈ T, if hp : p ∈ T then
            ‖(1 : ℂ) - φ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ : ↥(Subgroup.closure (a '' (T : Set P)))))‖
          else 0) / (T.card : ℝ) ≤ r0} ≤ K) :
    ∃ S : Finset P, (Fintype.card P : ℝ) / 2 ≤ (S.card : ℝ) ∧
      ∀ ψ : AddChar (Additive ↥(Subgroup.closure (a '' (S : Set P)))) ℂ, ψ ≠ 0 →
        (S.card : ℝ) * X ^ (-δ) ≤
          ∑ p ∈ S, (if hp : p ∈ S then
            |Complex.arg (ψ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ : ↥(Subgroup.closure (a '' (S : Set P))))))| /
              (2 * Real.pi)
          else 0) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210e_select

end HigherCarmichael
