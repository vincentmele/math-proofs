/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_est`, Prove2Me theorem f99be554-c22f-5d64-9598-c645b19fba9c
  https://prove2.me/theorems/f99be554-c22f-5d64-9598-c645b19fba9c
Statement by vincentmele, published 2026-12-23 07:12 UTC.
Proof used: accepted submission 728d3b4a-54f3-4fb8-9830-b844862a0c27 by vincentmele,
  submitted 2026-12-23 07:13 UTC, accepted 2026-12-23 07:14 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_est.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_est`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_est
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_est (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ x / (2 * Real.log x) ≤ ((∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t)) ∧
      (((∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t)) * ∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m -
          3 * (k₁.divisors.card : ℝ) * |C| * (x / Real.log x ^ 2) ≤
        ∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ)) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ →
        ∑ m ∈ S, (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
          ((∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t)) * ∑ m ∈ S, hWeight c a k₁ r m + 3 * (k₁.divisors.card : ℝ) * |C| * (x / Real.log x ^ 2) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_est

end ABCarmichael
