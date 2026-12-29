/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245k_type_exists`, Prove2Me theorem 0339f8d7-dadc-5aed-b579-fcb6ae6a5b6b
  https://prove2.me/theorems/0339f8d7-dadc-5aed-b579-fcb6ae6a5b6b
Statement by vincentmele, published 2026-12-27 03:24 UTC.
Proof used: accepted submission acaaf39b-583c-4bdc-9e35-4d8ce04dae95 by vincentmele,
  submitted 2026-12-27 03:25 UTC, accepted 2026-12-27 03:26 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245k_type_exists.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_type_exists`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_6_1_key_step
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245k_type_exists

namespace L2MinusVanishing

open Classical in
theorem p245k_type_exists : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 →
    L2minus n ≠ 0 →
    (¬ ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ x ^ (1 / 4 : ℝ) < d ∧ (Pplus d : ℝ) ≤ T1 x) →
    ∃ (R Λ : Finset ℕ) (n1 : ℕ), R ⊆ primesIcc5 (y1 x) ∧ 1 ≤ n1 ∧ (n1 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧ (∀ ℓ ∈ Λ, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ n1 →
        t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ Λ ∧ ∃ ℓ ∈ Λ, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      (∃ f : ℕ → ℕ, Set.InjOn f (Λ : Set ℕ) ∧
        ∀ ℓ ∈ Λ, (f ℓ).Prime ∧ f ℓ ∣ n1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) ∧
      (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ R)) ∧ (∀ ℓ ∈ Λ, ℓ ∣ n + 1) ∧ n1 ∣ n ∧
      ∀ p : ℕ, p ∈ Sprime x R → p ∉ Λ → ¬ p ∣ n / n1 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_type_exists

end L2MinusVanishing
