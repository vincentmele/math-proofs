/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_Hbad`, Prove2Me theorem 45207e58-84b7-5430-8da2-7617cfbff61f
  https://prove2.me/theorems/45207e58-84b7-5430-8da2-7617cfbff61f
Statement by vincentmele, published 2026-12-23 07:12 UTC.
Proof used: accepted submission b1257e1c-cfdd-4403-a6b3-fe3570fc2f63 by vincentmele,
  submitted 2026-12-23 07:14 UTC, accepted 2026-12-23 07:16 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_Hbad.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_Hbad`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_Hbad
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_Hbad (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        ∑ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
          hWeight c a k₁ r m ≤ (Real.log ((1 / 2 - η) / β) + δ) * (κ * Real.log 2)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_Hbad

end ABCarmichael
