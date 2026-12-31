/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_euler_tau`, Prove2Me theorem 3878362b-b2da-5885-9a54-eb7efe9f5410
  https://prove2.me/theorems/3878362b-b2da-5885-9a54-eb7efe9f5410
Statement by vincentmele, published 2026-12-30 04:49 UTC.
Proof used: accepted submission b580ea7e-3923-499c-abcf-c2692552e740 by vincentmele,
  submitted 2026-12-30 04:59 UTC, accepted 2026-12-30 05:01 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_euler_tau.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler_tau`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_euler_tau

namespace LarsenShiftedCarmichael

theorem p246n_euler_tau (s : ℕ) (hs : 1 ≤ s) (a : ℕ → ℝ) (ha1 : a 1 = 1)
    (hamul : ∀ m n, m.Coprime n → a (m * n) = a m * a n)
    (haloc : ∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k}) :
    (∀ n, 1 ≤ n → 0 ≤ a n) ∧
      (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s) ∧
      (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        |∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2| ≤
          Y * (1 + Real.log Y) ^ s) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler_tau

end LarsenShiftedCarmichael
