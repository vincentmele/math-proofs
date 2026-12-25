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
