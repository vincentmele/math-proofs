/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ArtinPrimitiveRoots.bombieri_vinogradov`, Prove2Me theorem dbd3ab85-7d0a-428f-82a1-40ed9790e616
  https://prove2.me/theorems/dbd3ab85-7d0a-428f-82a1-40ed9790e616
Submission a5d4e8ee-ec45-4da4-b776-0021a44ae312 by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 20:46 UTC.
Statement by dbenbenn, published 2026-10-08 09:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-10-08 20:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinSieve
import Theorems.Thm_ArtinPrimitiveRoots_psi_bombieri_vinogradov
import Theorems.Thm_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi

open ArtinPrimitiveRoots Real in
theorem _root_.P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov (A' η : ℝ) (hA' : 0 < A') (hη : 0 < η) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η)⌉₊).filter (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η)),
          |(primeCountingAP Y q (v q) : ℝ) - logIntegral Y / Nat.totient q| ≤
        C * (Y * log Y ^ (-A')) :=
  ArtinPrimitiveRoots.bombieri_vinogradov_of_psi
    (fun A η hA hη => ArtinPrimitiveRoots.psi_bombieri_vinogradov A η hA hη) A' η hA' hη
