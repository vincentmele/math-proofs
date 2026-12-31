/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_lemma_7_7`, Prove2Me theorem d7d45f2b-f7e6-58ac-96ad-1ca2475386bb
  https://prove2.me/theorems/d7d45f2b-f7e6-58ac-96ad-1ca2475386bb
Statement by vincentmele, published 2026-12-30 00:45 UTC.
Proof used: accepted submission eca6063b-6e09-471c-8d1a-aa279bd4b1e0 by vincentmele,
  submitted 2026-12-30 01:02 UTC, accepted 2026-12-30 01:05 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_lemma_7_7.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_7`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_lemma_7_7

namespace LarsenShiftedCarmichael

theorem p246r_lemma_7_7 (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 2 * ρ < σ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (Q₁ Q₂ : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y) → Disjoint Q₁ Q₂ →
      1 ≤ w → 2 * w ≤ Q₁.card → (Q₁.card : ℝ) ≤ y → (Q₁.card : ℝ) ≤ y ^ ρ * w →
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ σ ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2) →
      ∀ p : ℕ, ((Q₂.filter fun q => q ≡ 1 [MOD p]).card : ℝ) ≤ y ^ ρ →
      1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
      ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
        |(((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w ∧
              d ≡ a [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
          (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_7

end LarsenShiftedCarmichael
