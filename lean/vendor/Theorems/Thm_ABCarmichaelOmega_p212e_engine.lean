/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_engine`, Prove2Me theorem 926fc651-de21-5eba-9ae5-efce3abe2f28
  https://prove2.me/theorems/926fc651-de21-5eba-9ae5-efce3abe2f28
Statement by vincentmele, published 2026-12-25 00:36 UTC.
Proof used: accepted submission ceaec2ff-edf0-4089-8372-7e1aab532095 by vincentmele,
  submitted 2026-12-25 00:54 UTC, accepted 2026-12-25 00:55 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_engine.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_engine`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_engine
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_engine (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ (∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ n' m : ℕ, 1 ≤ m → 4 * m ≤ n' → n' ≤ P.card →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) →
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ)))) ≤ 1 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
          subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_engine

end ABCarmichaelOmega
