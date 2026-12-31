/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_reduction`, Prove2Me theorem bed58c2e-0249-5a28-bae1-8331392183d9
  https://prove2.me/theorems/bed58c2e-0249-5a28-bae1-8331392183d9
Statement by vincentmele, published 2026-12-29 21:26 UTC.
Proof used: accepted submission af6014b8-85bb-4364-8e70-00b6a408e95b by vincentmele,
  submitted 2026-12-29 21:26 UTC, accepted 2026-12-29 21:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_reduction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_reduction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_reduction

namespace LarsenShiftedCarmichael

open Classical in
theorem p246v_reduction (d : ℕ) (hd : 1 ≤ d) (Q X : ℝ) (hQ : 1 ≤ Q) (hX : 1 ≤ X) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => 2 * d ∣ q), apError X q ≤
      6 * (1 + Real.log Q) ^ 2 *
          (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ X'‖) +
        2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_reduction

end LarsenShiftedCarmichael
