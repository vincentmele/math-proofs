/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_N2`, Prove2Me theorem 4f191264-96c9-5b7c-ab4f-082dd2525cbf
  https://prove2.me/theorems/4f191264-96c9-5b7c-ab4f-082dd2525cbf
Statement by vincentmele, published 2026-12-23 07:13 UTC.
Proof used: accepted submission 40b8605e-236a-48d3-ab7a-95afb5828b1c by vincentmele,
  submitted 2026-12-23 08:00 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_N2.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_N2`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_N2
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_N2 (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (hBT : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) ≤
        (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
          (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_N2

end ABCarmichael
