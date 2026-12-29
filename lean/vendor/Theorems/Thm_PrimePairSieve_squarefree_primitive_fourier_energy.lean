/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `PrimePairSieve_squarefree_primitive_fourier_energy`, Prove2Me theorem 9e02419f-6b64-4e1f-bafa-93f2120d65e4
  https://prove2.me/theorems/9e02419f-6b64-4e1f-bafa-93f2120d65e4
Statement by cm_beta, published 2026-09-20 18:18 UTC.
Proof used: accepted submission 70bc5017-e70d-487c-b41d-a3a19e3ee408 by cm_beta,
  submitted 2026-09-20 18:20 UTC, accepted 2026-09-20 18:20 UTC;
  its module is `vendor/Proofs/Sol_PrimePairSieve_squarefree_primitive_fourier_energy.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-20 18:18 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_PrimePairSieve_squarefree_primitive_fourier_energy`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Squarefree
import P2MRelease.Close
import Proofs.Sol_PrimePairSieve_squarefree_primitive_fourier_energy
open scoped BigOperators
set_option autoImplicit false

theorem PrimePairSieve_squarefree_primitive_fourier_energy
    (q : ℕ) [NeZero q] (d : ℕ) (hq : Squarefree q) (hd : 2 ∣ d)
    (A : Finset ℕ)
    (hA : ∀ n ∈ A, ∀ p ∈ q.primeFactors, ¬ p ∣ n*(n+d)) :
    (∏ p ∈ q.primeFactors,
      if p ∣ d then 1 / ((p : ℝ)-1) else 2 / ((p : ℝ)-2)) * (A.card : ℝ)^2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ n ∈ A, ZMod.stdAddChar (u.val*(n : ZMod q))‖^2 := by p2m_close @P2MRelease.sol_PrimePairSieve_squarefree_primitive_fourier_energy
