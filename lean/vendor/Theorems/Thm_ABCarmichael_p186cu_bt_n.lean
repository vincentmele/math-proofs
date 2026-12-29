/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_bt_n`, Prove2Me theorem 64429211-fa81-5c9c-b085-b13ac7602aa7
  https://prove2.me/theorems/64429211-fa81-5c9c-b085-b13ac7602aa7
Statement by vincentmele, published 2026-12-23 07:50 UTC.
Proof used: accepted submission 646b298f-7724-4224-99d6-1b6a0b702164 by vincentmele,
  submitted 2026-12-23 07:52 UTC, accepted 2026-12-23 07:54 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_bt_n.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_bt_n`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_bt_n
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_bt_n (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (M : ℝ → ℝ)
    (hBT : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (σ : ℝ) (hσ : 0 < σ) (hση : 3 * σ < 1 / 2 - η) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x ^ (1 / 2 + η + σ)⌋₊ →
      (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊(2 : ℝ) * M x⌋₊ : Finset ℕ), (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
        (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) *
          (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_bt_n

end ABCarmichael
