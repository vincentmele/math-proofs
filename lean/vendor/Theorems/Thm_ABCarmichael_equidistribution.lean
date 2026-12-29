/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.equidistribution`, Prove2Me theorem eb38e7d6-c58e-5b87-b2b1-736e3aa34730
  https://prove2.me/theorems/eb38e7d6-c58e-5b87-b2b1-736e3aa34730
Statement by vincentmele, published 2026-12-22 20:39 UTC.
Proof used: accepted submission 45abbfa8-b7aa-4721-8ecb-bc3817898436 by vincentmele,
  submitted 2026-12-22 21:25 UTC, accepted 2026-12-22 21:26 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_equidistribution.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_equidistribution`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_equidistribution
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem equidistribution (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    3 / 2 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ qs : Fin k → ℕ, Function.Injective qs →
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) →
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) →
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1)) / 2‖ ≤
        3 / 2 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k →
    ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
    ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
    (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
    Real.log (8 * D) ≤ ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)) →
    ∀ g : ℤ, IsCoprime g (L' : ℤ) →
      |subsetProductProb P' qs ρ L' g -
          (Nat.totient (Nat.gcd L' k₀) : ℝ) / (Nat.totient L' : ℝ) *
            subsetProductProb P' qs ρ (Nat.gcd L' k₀) g| ≤ 1 / (4 * (Nat.totient L' : ℝ)) ∧
      (Nat.gcd L' k₀ = 1 →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g ∧
        subsetProductProb P' qs ρ L' g ≤ 5 / (4 * (Nat.totient L' : ℝ))) := by
  p2m_close @P2MRelease.sol_ABCarmichael_equidistribution

end ABCarmichael
