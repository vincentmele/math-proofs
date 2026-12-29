/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.correction_primes_avoiding`, Prove2Me theorem 4d276033-4290-5074-b2f8-2b5fb10a8e08
  https://prove2.me/theorems/4d276033-4290-5074-b2f8-2b5fb10a8e08
Statement by vincentmele, published 2026-12-27 02:18 UTC.
Proof used: accepted submission 061a8eb2-0a3b-4e0b-9f55-0671683228e7 by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:26 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_correction_primes_avoiding.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_correction_primes_avoiding`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_correction_primes_avoiding

namespace GP2aLowerHalf

theorem correction_primes_avoiding (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, ABCarmichael.IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) →
      61 * (κ : ℝ) * (F.card : ℝ) * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        ABCarmichael.IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | ABCarmichael.IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ → ℝ,
      (∀ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ) →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, ABCarmichael.IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          (∫ θ in (0 : ℝ)..1,
            w x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) ≤
        3 / 2 * (0.71 : ℝ) ^ κ *
          ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀}, (∫ θ in (0 : ℝ)..1, w x θ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_correction_primes_avoiding

end GP2aLowerHalf
