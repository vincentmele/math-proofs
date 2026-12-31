/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_lc_residues`, Prove2Me theorem f8cd6538-27ad-56ab-af4e-994b2b03362a
  https://prove2.me/theorems/f8cd6538-27ad-56ab-af4e-994b2b03362a
Statement by vincentmele, published 2026-12-30 19:00 UTC.
Proof used: accepted submission e63b3bc1-9938-4d64-bcf2-eb69365d29a1 by vincentmele,
  submitted 2026-12-30 19:34 UTC, accepted 2026-12-30 19:36 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_lc_residues.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_lc_residues`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_lc_residues

namespace LarsenShiftedCarmichael

theorem lemma_lc_residues (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ n ≡ 1 [ZMOD 12]) :
    ∃ a₁ a₂ : ℤ, Int.gcd a₁ (Nat.lcm q 4) = 1 ∧ Int.gcd a₂ (Nat.lcm q 4) = 1 ∧
      a₁ ≡ 1 [ZMOD 4] ∧ a₂ ≡ 1 [ZMOD 4] ∧
      (∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a₁ + 1 ∧ ¬ (ℓ : ℤ) ∣ a₂ + 1) ∧
      a₁ * a₂ ≡ a [ZMOD q] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_lc_residues

end LarsenShiftedCarmichael
