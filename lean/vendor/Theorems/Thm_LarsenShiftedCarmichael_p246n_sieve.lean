/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_sieve`, Prove2Me theorem 8f44d7d8-9845-53c7-b5f6-78bdd1c643e9
  https://prove2.me/theorems/8f44d7d8-9845-53c7-b5f6-78bdd1c643e9
Statement by vincentmele, published 2026-12-30 04:20 UTC.
Proof used: accepted submission a92b522c-d4d1-4b87-8348-668ac2ccbe9f by vincentmele,
  submitted 2026-12-30 04:45 UTC, accepted 2026-12-30 04:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_sieve

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_sieve (s : ℕ) (hs : 0 < s) (P : Finset ℕ) (Q : ℝ)
    (Z : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (hZ : ∀ Ψ ∈ Z, ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime ∧ Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ T, Ψ ℓ = 1) ∧
      ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ Q ∧ (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖) :
    (Z.card : ℝ) * (P.card : ℝ) ^ 2 ≤
      4 * ((P.card : ℝ) * ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card +
        ∑ p ∈ P, ∑ p' ∈ P.erase p, |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)|) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_sieve

end LarsenShiftedCarmichael
