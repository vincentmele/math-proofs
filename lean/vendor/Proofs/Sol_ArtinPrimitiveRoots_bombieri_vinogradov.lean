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
