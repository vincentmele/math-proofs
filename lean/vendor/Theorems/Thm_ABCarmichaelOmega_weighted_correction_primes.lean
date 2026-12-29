/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.weighted_correction_primes`, Prove2Me theorem e24f9dfa-2e38-53df-8fc0-5260df1a1c74
  https://prove2.me/theorems/e24f9dfa-2e38-53df-8fc0-5260df1a1c74
Statement by vincentmele, published 2026-12-25 00:27 UTC.
Proof used: accepted submission fbf5ec51-302a-44ef-9cb1-ad67566d9aab by vincentmele,
  submitted 2026-12-25 00:43 UTC, accepted 2026-12-25 00:45 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_weighted_correction_primes.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_weighted_correction_primes`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_weighted_correction_primes
open ABCarmichael

namespace ABCarmichaelOmega

theorem weighted_correction_primes (hGRH : GRHStatement) :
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
    ∀ w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ → ℝ,
      (∀ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          (∫ θ in (0 : ℝ)..1,
            w x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) ≤
        3 / 2 * (0.71 : ℝ) ^ k *
          ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀}, (∫ θ in (0 : ℝ)..1, w x θ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_weighted_correction_primes

end ABCarmichaelOmega
