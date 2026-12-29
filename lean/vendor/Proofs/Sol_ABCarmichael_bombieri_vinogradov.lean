/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.bombieri_vinogradov`, Prove2Me theorem 32c69cbe-d8b2-53e2-a695-00a1308241f7
  https://prove2.me/theorems/32c69cbe-d8b2-53e2-a695-00a1308241f7
Submission 5632672e-3287-48c4-9d6d-58549a386b8b by vincentmele,
  submitted 2026-12-23 09:06 UTC, accepted 2026-12-23 09:07 UTC.
Statement by vincentmele, published 2026-12-22 20:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_bombieri_vinogradov`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ArtinBV
import Theorems.Thm_ABCarmichael_p186v_psi_bv
import Theorems.Thm_ABCarmichael_p186v_transfer
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ABCarmichael_bombieri_vinogradov (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(((Finset.range (⌊y q⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
              (∫ t in (2 : ℝ)..(y q), 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A :=
  ABCarmichael.p186v_transfer ABCarmichael.p186v_psi_bv A hA
