/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_poolcount`, Prove2Me theorem 11412847-9419-5c9c-8df5-cddc4429b561
  https://prove2.me/theorems/11412847-9419-5c9c-8df5-cddc4429b561
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Proof used: accepted submission fbc3c4a2-70de-4fc5-b479-d3e732e63372 by vincentmele,
  submitted 2026-12-30 04:56 UTC, accepted 2026-12-30 05:00 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_poolcount.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolcount`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_poolcount

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_poolcount (L k ℓ₀ : ℕ) (hL : 0 < L) (hk : 0 < k) (hℓ₀ : 0 < ℓ₀)
    (C A : Finset ℕ) (hAC : A ⊆ C) (hC : ∀ p ∈ C, p.Prime ∧ Nat.Coprime p L ∧ Nat.Coprime p k)
    (τ mo : ℕ) (hτ : Nat.Coprime τ k) (hmo : Odd mo) (hAτ : (∏ p ∈ A, p) ^ mo ≡ τ ^ mo [MOD k])
    (hL4 : ¬ 4 ∣ carLam L)
    (hLk : ∀ r ∈ (Nat.totient L).primeFactors, r ≠ 2 → ¬ r ∣ Nat.totient k * ℓ₀)
    (H : ℕ) (hk2 : 2 ^ padicValNat 2 (Nat.totient k) ≤ H)
    (D R : ℝ) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hNC : ∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < R → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ s = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ))
    (n : ℕ) (η R' : ℝ) (hn : 1 ≤ n) (hnC : n ≤ C.card) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hR' : R' * ℓ₀ ≤ R)
    (hcov : ∀ S ⊆ Finset.range k, R' * (S.card : ℝ) ≤ k →
      ((((C.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
        η * (((C.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ))
    (hlam : 2 ≤ carLam L)
    (hDavnum : ((carLam L * H * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * k * ℓ₀ : ℕ) : ℝ)) ≤ (carLam L : ℝ) ^ 2)
    (hlamR : 4 * (n : ℝ) * ((carLam L * H * ℓ₀ : ℕ) : ℝ) * R ≤ (carLam L : ℝ) ^ 2)
    (m : ℕ) (hmJ : m ≤ carLam L ^ 10)
    (hcosm : Real.cos (1 / (2 * (carLam L : ℝ) ^ 2)) ^ m ≤ Real.exp (-(carLam L : ℝ) ^ 5))
    (δ : ℝ) (hδ : ((L * k * ℓ₀ : ℕ) : ℝ) * ((carLam L ^ 10).choose m : ℝ) *
      (1 - 1 / D) ^ (carLam L ^ 10 - m) ≤ δ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1 / 4) (J' : ℕ) (hJJ' : carLam L ^ 10 ≤ J')
    (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ ((C \ A).card : ℝ) / 2)
    (hM : Real.exp (-(carLam L : ℝ) ^ 5) + Real.cos (1 / (2 * (carLam L : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * γ ^ 2 * J') ≤ ((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (carLam L ^ 2 + 1)) :
    (1 - (δ + (A.card : ℝ) * ((carLam L ^ 10 : ℕ) : ℝ) / C.card)) *
        (((C \ A).card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) *
        (((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (carLam L ^ 2 + 1) -
          (Real.exp (-(carLam L : ℝ) ^ 5) + Real.cos (1 / (2 * (carLam L : ℝ) ^ 2)) ^ J' +
            2 * Real.exp (-2 * γ ^ 2 * J'))) ≤
      ((((C \ A).powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ (∏ p ∈ T, p) ≡ 1 [MOD L] ∧
          (∏ p ∈ A, p) * (∏ p ∈ T, p) ≡ τ [MOD k] ∧ T.card ≡ 0 [MOD ℓ₀]).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolcount

end LarsenShiftedCarmichael
