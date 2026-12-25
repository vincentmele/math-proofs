import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210e_char_bound

namespace HigherCarmichael

theorem p210e_char_bound
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (X r0 : ℝ) (hX : 10 ≤ X) (hr0nonneg : 0 ≤ r0) (hr0lt : r0 < 1)
    (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (P : Finset ℕ) (hNpos_nat : 0 < P.card) (hPcop : ∀ p ∈ P, Nat.Coprime p M)
    (hPprog : ∀ p ∈ P, p ∈ ((Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime).filter
      (fun p => p % A = A - 1))
    (hPH : ∀ p (hp : p ∈ P), ZMod.unitOfCoprime p (hPcop p hp) ∈ H)
    (T : Finset ↥P)
    (hTcard : (P.card : ℝ) / 2 ≤ (T.card : ℝ))
    (hsmallE : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      ((T.image Subtype.val).card : ℝ) * (1 - r0) ^ 2 / 2) :
    let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
    ((Subgroup.closure (a '' (T : Set ↥P))).relIndex H : ℝ) ≤
        (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) ∧
    (Nat.card {φ : AddChar (Additive ↥(Subgroup.closure (a '' (T : Set ↥P)))) ℂ //
        (∑ p ∈ T, if hp : p ∈ T then
            ‖(1 : ℂ) - φ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ :
                ↥(Subgroup.closure (a '' (T : Set ↥P)))))‖
          else 0) / (T.card : ℝ) ≤ r0} : ℝ) ≤
        (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210e_char_bound

end HigherCarmichael
