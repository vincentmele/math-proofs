/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_jacobi_factor`, Prove2Me theorem bc7f4566-63dd-5ad0-b508-36762239eb98
  https://prove2.me/theorems/bc7f4566-63dd-5ad0-b508-36762239eb98
Submission 68843831-dd9c-4da9-8fc7-c5ff99aa7948 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_jacobi_factor`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_jacobi_factor (a : ℤ) (n : ℕ) (hn : n ≠ 0) :
    jacobiSym a n = ∏ p ∈ n.primeFactors, jacobiSym a p ^ n.factorization p := by
  have h := Nat.multiplicative_factorization (fun m => jacobiSym a m) ?_ (jacobiSym.one_right a) hn
  · rw [h, Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    exact jacobiSym.pow_right a p _
  · intro x y hxy
    by_cases hx : x = 0
    · subst hx
      have : y = 1 := by simpa using hxy
      subst this; simp [jacobiSym.zero_right]
    by_cases hy : y = 0
    · subst hy
      have : x = 1 := by simpa using hxy
      subst this; simp [jacobiSym.zero_right]
    exact jacobiSym.mul_right' a hx hy
