/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.supply_korselt_modulus`, Prove2Me theorem 385130a7-4aa2-54b4-8ca2-b3c279b9f72a
  https://prove2.me/theorems/385130a7-4aa2-54b4-8ca2-b3c279b9f72a
Statement by vincentmele, published 2026-12-26 21:21 UTC.
Proof used: accepted submission 9b08f3fd-733e-4ff5-af8f-c9cbb73eda88 by vincentmele,
  submitted 2026-12-27 02:04 UTC, accepted 2026-12-27 02:06 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_supply_korselt_modulus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_supply_korselt_modulus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_supply_korselt_modulus

namespace GP2aLowerHalf

theorem supply_korselt_modulus :
    (∀ Y T : ℝ, 1 < Y → 1 < T → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        ∀ n : ℕ, 1 < n → (n : ℝ) ≤ T → n ≡ 1 [MOD L'] →
          (L' : ℝ) < T ∧ P.card ≤ (L'.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card) ∧
    (∀ A ε : ℝ, 1 < A → 0 < ε → ∃ Y₁ : ℝ, ∀ Y T : ℝ, 1 < Y → 1 < T → Y₁ ≤ Y →
      Real.log T ≤ Real.log Y ^ A →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        (∃ n : ℕ, 1 < n ∧ (n : ℝ) ≤ T ∧ n ≡ 1 [MOD L']) →
          (P.card : ℝ) ≤ Y ^ (1 - 1 / A + ε)) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_supply_korselt_modulus

end GP2aLowerHalf
