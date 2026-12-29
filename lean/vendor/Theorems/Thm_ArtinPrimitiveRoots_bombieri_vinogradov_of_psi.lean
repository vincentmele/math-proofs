/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.bombieri_vinogradov_of_psi`, Prove2Me theorem d45a468d-e832-489a-8625-349163a44150
  https://prove2.me/theorems/d45a468d-e832-489a-8625-349163a44150
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Proof used: accepted submission 7968753e-93c5-4280-a5c5-b8c2a26e50e0 by dbenbenn,
  submitted 2026-10-08 16:47 UTC, accepted 2026-10-08 16:52 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinSieve
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi

namespace ArtinPrimitiveRoots

open Finset Real

theorem bombieri_vinogradov_of_psi
    (h : ∀ A η : ℝ, 0 < A → 0 < η → ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ (1 / 2 - η)⌋₊, |psiAP X q (a q) - X / q.totient|
        ≤ C * (X * log X ^ (-A)))
    (A' η : ℝ) (hA' : 0 < A') (hη : 0 < η) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η)⌉₊).filter (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η)),
          |(primeCountingAP Y q (v q) : ℝ) - logIntegral Y / Nat.totient q| ≤
        C * (Y * log Y ^ (-A')) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi

end ArtinPrimitiveRoots
