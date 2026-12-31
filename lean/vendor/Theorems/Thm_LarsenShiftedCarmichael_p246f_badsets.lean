/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_badsets`, Prove2Me theorem b61e196f-62e9-5413-be89-36a577daddc2
  https://prove2.me/theorems/b61e196f-62e9-5413-be89-36a577daddc2
Statement by vincentmele, published 2026-12-30 04:59 UTC.
Proof used: accepted submission d7408ac1-800d-4206-bec8-46ff53c68a69 by vincentmele,
  submitted 2026-12-30 05:19 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_badsets.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_badsets`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_badsets

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_badsets (ι : ℝ) (hι : 0 < ι) (n : ℕ) (hn : 1 ≤ n) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (C K : Finset ℕ) (J a Hmax M j ℓ₀ : ℕ) (Bf : Finset ℕ → Finset ℕ),
      (∀ p ∈ C, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ (2 : ℝ)) → x ^ ((1 : ℝ) / 200) ≤ (C.card : ℝ) →
      (∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) ∧
        2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax) →
      0 < J → J ≤ C.card → (∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M) →
      Hmax ^ 2 * J ^ 4 < C.card → 1 ≤ j → 4 * j ≤ J ^ 2 → (M : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j →
      32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (M : ℝ) ^ 2 →
      16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
        ((C.card : ℝ) / J) ^ a →
      n ≤ C.card → (K.card : ℝ) ≤ (C.card.choose n : ℝ) → 0 < ℓ₀ →
      ∃ E ⊆ K, (E.card : ℝ) ≤ 2 * x / Real.log x ^ 2 +
          (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x / (Real.log x * Real.log (Real.log x) ^ 2) ∧
        ∀ k ∈ K, k ∉ E →
          (∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 →
            ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ r = 1 → ∀ z : ℂ,
              (C.card : ℝ) ≤ Real.log x * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ)) ∧
          (∀ S ⊆ Finset.range k,
            Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k →
            ((((C.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
              (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
          (∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
            (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
            ∃ mo : ℕ, Odd mo ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ mo ≡ τ ^ mo [MOD k]) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_badsets

end LarsenShiftedCarmichael
