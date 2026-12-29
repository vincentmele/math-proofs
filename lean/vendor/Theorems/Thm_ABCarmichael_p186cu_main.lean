/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_main`, Prove2Me theorem 6d514d97-15dc-5adb-823b-dd3fab456602
  https://prove2.me/theorems/6d514d97-15dc-5adb-823b-dd3fab456602
Statement by vincentmele, published 2026-12-23 07:12 UTC.
Proof used: accepted submission 80198531-5dbc-455e-b276-faf0c3e6b24d by vincentmele,
  submitted 2026-12-23 07:16 UTC, accepted 2026-12-23 07:17 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_main.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_main`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_main
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_main (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ x : ℝ in atTop,
      c₀ * x / Real.log x ≤
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_main

end ABCarmichael
