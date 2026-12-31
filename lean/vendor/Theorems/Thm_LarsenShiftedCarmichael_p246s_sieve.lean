/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_sieve`, Prove2Me theorem c1603faf-b73f-5ad5-9c39-c78587f20699
  https://prove2.me/theorems/c1603faf-b73f-5ad5-9c39-c78587f20699
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Proof used: accepted submission 7c980e0e-37a8-4be5-be69-b78231fb6e8c by vincentmele,
  submitted 2026-12-29 23:23 UTC, accepted 2026-12-29 23:24 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_sieve

namespace LarsenShiftedCarmichael

theorem p246s_sieve (v : ℤ) (W c : ℕ) (hW : 0 < W) (hW2 : 2 ∣ W) (hc : Nat.Coprime c W) (x z : ℝ) :
    ∃ (S : BoundingSieve) (j : ℕ → ℕ),
      (∀ p ∈ S.prodPrimes.primeFactors, ¬ p ∣ W ∧ jacobiSym v p = -1 ∧ (p : ℝ) < z) ∧
      (∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1)) ∧
      S.totalMass = (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient W : ℝ) ∧
      (∀ q : ℕ, Nat.Coprime (j q) q) ∧
      (∀ d ∈ S.prodPrimes.divisors, |S.rem d| =
        |((((Finset.range (⌊x⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ j (d * W) [MOD d * W])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient (d * W) : ℝ)|) ∧
      S.siftedSum = ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → ¬ ℓ ∣ W → jacobiSym v ℓ = -1 → z ≤ (ℓ : ℝ)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_sieve

end LarsenShiftedCarmichael
