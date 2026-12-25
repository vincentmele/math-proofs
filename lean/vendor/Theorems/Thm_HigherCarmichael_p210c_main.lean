import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_main
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_main (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ (P : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ P, m p ≠ 0 ∧ (m p : ℝ) ≤ x ^ 5) →
      (∀ ℓ : ℕ, ((P.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ m p)).image (fun p => p % ℓ)).card ≤ 4) →
      (∀ p ∈ P, ∀ q ∈ P,
        (∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m p → ℓ ∣ m q → p % ℓ = q % ℓ) →
          p ≡ q [MOD Nat.gcd (m p) (m q)]) →
      ∃ P₁ ⊆ P, x ^ (-ε) * (P.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD m p] := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_main

end HigherCarmichael
