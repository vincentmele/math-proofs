/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186t_split`, Prove2Me theorem 5e30b721-c7e1-5ed2-aed8-ccad4cc01c53
  https://prove2.me/theorems/5e30b721-c7e1-5ed2-aed8-ccad4cc01c53
Statement by vincentmele, published 2026-12-23 09:03 UTC.
Proof used: accepted submission 3422446d-0057-4295-baab-367d13920332 by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186t_split.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 09:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186t_split`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_split

namespace ABCarmichael

theorem p186t_split (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d)
    (hw : ∀ a b, 1 ≤ a → a ≤ b → w b ≤ w a) :
    ((Nat.totient K : ℝ) / K) * ∑ d ∈ (Finset.Icc 1 n).filter Squarefree, w d / Nat.totient d ≤
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
        w d / Nat.totient d := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_split

end ABCarmichael
