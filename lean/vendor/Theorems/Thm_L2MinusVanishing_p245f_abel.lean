/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245f_abel`, Prove2Me theorem 4c07ff4c-1549-5082-ae5e-f0ea06447e36
  https://prove2.me/theorems/4c07ff4c-1549-5082-ae5e-f0ea06447e36
Statement by vincentmele, published 2026-12-27 01:39 UTC.
Proof used: accepted submission f8149ecd-6428-4885-969c-ae9f45d282cc by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245f_abel.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245f_abel`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245f_abel

namespace L2MinusVanishing

theorem p245f_abel (P : ℕ → Prop) (dP : DecidablePred P) (a t₀ T : ℝ) (ha : 0 ≤ a) (h3 : 3 ≤ t₀)
    (hT : t₀ ≤ T)
    (hS : ∀ t : ℝ, t₀ ≤ t → t ≤ T → a * t / Real.log t ≤ (((Finset.Icc 1 ⌊t⌋₊).filter P).card : ℝ)) :
    a * (Real.log (Real.log T) - Real.log (Real.log t₀)) - 1 ≤
      ∑ k ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun k : ℕ => P k ∧ t₀ < (k : ℝ)), 1 / (k : ℝ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245f_abel

end L2MinusVanishing
