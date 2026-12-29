/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245k_sum_types`, Prove2Me theorem 321049bb-22c8-5b18-852c-ef82be678e43
  https://prove2.me/theorems/321049bb-22c8-5b18-852c-ef82be678e43
Statement by vincentmele, published 2026-12-27 03:20 UTC.
Proof used: accepted submission 3b6747f9-7056-46f1-b903-ecfeb623d335 by vincentmele,
  submitted 2026-12-27 03:21 UTC, accepted 2026-12-27 03:22 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245k_sum_types.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_sum_types`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_6_bt_sum
import Theorems.Thm_L2MinusVanishing_p245k_smooth_sum
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245k_sum_types

namespace L2MinusVanishing

open Classical in
theorem p245k_sum_types : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ 𝒯 : Finset (ℕ × Finset ℕ),
    (∀ τ ∈ 𝒯, 1 ≤ τ.1 ∧ (∀ ℓ ∈ τ.2, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ τ.1 → t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ ∃ ℓ ∈ τ.2, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      ∃ f : ℕ → ℕ, Set.InjOn f (τ.2 : Set ℕ) ∧
        ∀ ℓ ∈ τ.2, (f ℓ).Prime ∧ f ℓ ∣ τ.1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) →
    ∑ τ ∈ 𝒯, (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) ≤ Real.exp 1 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_sum_types

end L2MinusVanishing
