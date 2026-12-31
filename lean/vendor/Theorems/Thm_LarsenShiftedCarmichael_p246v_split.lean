/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_split`, Prove2Me theorem e0cb7ed2-cb96-584c-88e7-e3b0c32228d2
  https://prove2.me/theorems/e0cb7ed2-cb96-584c-88e7-e3b0c32228d2
Statement by vincentmele, published 2026-12-29 21:19 UTC.
Proof used: accepted submission d953c224-f237-492f-956f-2dd0f5b53ed1 by vincentmele,
  submitted 2026-12-29 21:19 UTC, accepted 2026-12-29 21:21 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_split.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_split`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_split

namespace LarsenShiftedCarmichael

theorem p246v_split (d : ℕ) (hd : 1 ≤ d) (hodd : ¬ 2 ∣ d) (hφ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ))
    (Q L E : ℝ) (hL : 1 ≤ L) (s : ℕ)
    (hs : ∀ q₁ : ℕ, 1 ≤ q₁ → s ∣ q₁ → ¬ (2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)))
    (M : ℕ → ℝ) (hM : ∀ q₁, 0 ≤ M q₁) :
    ∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
        ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) * M q₁ ≤
      4 / d * ((∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          1 / L * (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter
              (fun q₁ : ℕ => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_split

end LarsenShiftedCarmichael
