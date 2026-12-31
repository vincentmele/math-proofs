/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_cofactors`, Prove2Me theorem 4d439c5f-8680-510c-a2b4-f2a74456ad65
  https://prove2.me/theorems/4d439c5f-8680-510c-a2b4-f2a74456ad65
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Proof used: accepted submission 02f1629b-d7c2-4a45-a2b6-f3a18dd0f549 by vincentmele,
  submitted 2026-12-30 02:58 UTC, accepted 2026-12-30 03:04 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_cofactors.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_cofactors`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_cofactors

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_cofactors (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀)
    (a₀ : ℤ) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ ρ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5 - ι) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 6 - 2 * ι) (C₄ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    ∀ (w : ℕ) (t x R₁ R₂ : ℝ) (Q₁ Q₂ : Finset ℕ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y) → Disjoint Q₁ Q₂ →
      2 * w < Q₁.card →
      (((Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card : ℝ) ≤ C₄ * y ^ (1 / 6 - 2 * ι)) →
      (∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 →
        y ^ ((1 / 6 - 2 * ι) * (1 + ι)) ≤ (r : ℝ)) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ c' : ℕ, Nat.Coprime c' (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
          ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ c' [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) ≤
            2 * (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q)) →
      ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
            x / Real.log x ^ 10)).card : ℝ) ≤
        (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) / 2 →
      ∃ dstar : ℕ, Nat.Coprime dstar q₀ ∧ ∃ K : Finset ℕ,
        c * x / (Real.log x * Real.log (Real.log x)) ≤ K.card ∧
        ∀ k ∈ K, x / Real.log x ^ 3 ≤ k ∧ (k : ℝ) ≤ x ∧ Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
          (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
            (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
              ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1) ∧
          (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Real.log x * Real.log (Real.log x)) ≤
            ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ∧
          (∀ H : Subgroup (ZMod (∏ q ∈ Q₂, q))ˣ, H ≠ ⊤ → Odd H.index →
            ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
                ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).card : ℝ) <
              (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
                (8 * (Real.log x * Real.log (Real.log x)))) ∧
          ∀ C : Finset ℕ, C ⊆ ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter
              fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image
                fun d => (((d * k : ℕ) : ℤ) + a).natAbs) →
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card ≤ 2 * C.card →
            ∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
              (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_cofactors

end LarsenShiftedCarmichael
