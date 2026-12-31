/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_moduli`, Prove2Me theorem 58516efe-93a7-509c-8ddf-6572b76d141d
  https://prove2.me/theorems/58516efe-93a7-509c-8ddf-6572b76d141d
Statement by vincentmele, published 2026-12-30 00:57 UTC.
Proof used: accepted submission b60f5870-499a-4577-8287-0714e9833cf2 by vincentmele,
  submitted 2026-12-30 01:26 UTC, accepted 2026-12-30 01:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_moduli.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_moduli`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_moduli

namespace LarsenShiftedCarmichael

theorem p246r_moduli (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 18 - 3 * ι)
    (κ : ℕ) (hκ : 20 ≤ κ) (δ : ℝ) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1) (B : ℕ) (s : ℕ → ℕ)
    (hs : ∀ A : ℝ, ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ A < (s x : ℝ)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₁ Q₂ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧ jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₁.card : ℝ) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₂.card : ℝ) ∧
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ ∧
      2 * ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ < Q₁.card ∧ 2 * ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ < Q₂.card ∧
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) ∧
      Disjoint Q₁ Q₂ ∧ (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) ∧
      (∀ (w : ℕ) (T X : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → T = y ^ w → X = T ^ (1 / (δ - 4 * ι)) →
        (Nat.gcd (s ⌊T * X⌋₊) (∏ q ∈ Q₁, q) : ℝ) < (s ⌊T * X⌋₊ : ℝ) / Real.log X ^ B ∧
        (Nat.gcd (s ⌊T * X⌋₊) (∏ q ∈ Q₂, q) : ℝ) < (s ⌊T * X⌋₊ : ℝ) / Real.log X ^ B) ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
          |(((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ ∧
                d ≡ a [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
              (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q) →
          |(((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ ∧
                d ≡ a [MOD ∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
              (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
            (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y) ∧
      (∀ p : ℕ, (1 - 1 / y ^ ((1 : ℝ) / 2)) * ((∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q : ℕ) : ℝ) ≤
        ((∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q).totient : ℝ)) ∧
      (∀ p : ℕ, (1 - 1 / y ^ ((1 : ℝ) / 2)) * ((∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q : ℕ) : ℝ) ≤
        ((∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q).totient : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_moduli

end LarsenShiftedCarmichael
