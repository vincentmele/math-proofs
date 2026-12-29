/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_pairs`, Prove2Me theorem 4f158828-dacd-5166-9a38-22a348d98233
  https://prove2.me/theorems/4f158828-dacd-5166-9a38-22a348d98233
Statement by vincentmele, published 2026-12-23 07:49 UTC.
Proof used: accepted submission 08cbc07b-cfbe-4dab-b639-ce671f13e6df by vincentmele,
  submitted 2026-12-23 07:51 UTC, accepted 2026-12-23 07:52 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_pairs.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_pairs`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_pairs
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_pairs (c : ℕ) (a : ℤ) (P I : Finset ℕ) (Nn : ℕ) (x β : ℝ)
    (hP : ∀ p ∈ P, a < (c : ℤ) * p) (hI : ∀ m ∈ I, 1 ≤ m)
    (hN : ∀ p ∈ P, ∀ m ∈ I, ∀ n : ℕ, (m : ℤ) * n = (c : ℤ) * p - a → n ≤ Nn)
    (Ls : Finset ℕ) (hLs : ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ → ℓ ≤ Nn → ℓ ∈ Ls) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
        ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      ∑ ℓ ∈ Ls, ∑ n ∈ (Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n),
        (((P.filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_pairs

end ABCarmichael
