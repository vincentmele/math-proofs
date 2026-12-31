/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_prop_7_6`, Prove2Me theorem ca6250fb-ee88-58e2-a17e-c025414ea392
  https://prove2.me/theorems/ca6250fb-ee88-58e2-a17e-c025414ea392
Statement by vincentmele, published 2026-12-30 00:56 UTC.
Proof used: accepted submission f7357b2d-5277-43fe-a935-7eb9669ab035 by vincentmele,
  submitted 2026-12-30 01:24 UTC, accepted 2026-12-30 01:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_prop_7_6.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop_7_6`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_prop_7_6

namespace LarsenShiftedCarmichael

theorem p246r_prop_7_6 (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 18 - 3 * ι)
    (κ : ℕ) (hκ : 20 ≤ κ) (s : ℕ → ℕ) (Z : ℝ → ℕ) (G : ℝ → ℝ)
    (hG : ∀ᶠ y in Filter.atTop, 1 ≤ G y ∧ G y < s (Z y) ∧ Real.logb 2 (G y) ≤ y ^ ((1 : ℝ) / 2)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₁ Q₂ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧ jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₁.card : ℝ) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₂.card : ℝ) ∧
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ ∧
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) ∧
      Disjoint Q₁ Q₂ ∧ (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) ∧
      (Nat.gcd (s (Z y)) (∏ q ∈ Q₁, q) : ℝ) < (s (Z y) : ℝ) / G y ∧
      (Nat.gcd (s (Z y)) (∏ q ∈ Q₂, q) : ℝ) < (s (Z y) : ℝ) / G y ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop_7_6

end LarsenShiftedCarmichael
