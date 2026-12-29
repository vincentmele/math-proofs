/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cs_tau`, Prove2Me theorem 6dc6d001-dda2-544d-bda5-b4c3a9f2bf98
  https://prove2.me/theorems/6dc6d001-dda2-544d-bda5-b4c3a9f2bf98
Statement by vincentmele, published 2026-12-23 06:30 UTC.
Proof used: accepted submission 3bdb3c0a-aa6d-4653-93a2-9d7673816f85 by vincentmele,
  submitted 2026-12-23 06:33 UTC, accepted 2026-12-23 06:35 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cs_tau.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 06:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cs_tau`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cs_tau
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cs_tau (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      δ * x / Real.log x ≤ ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) →
        x ^ (1 - ε) ≤ (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cs_tau

end ABCarmichael
