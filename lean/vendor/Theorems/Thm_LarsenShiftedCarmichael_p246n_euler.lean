/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_euler`, Prove2Me theorem a326e2bb-5a61-5c66-8dd3-6f54e9c21934
  https://prove2.me/theorems/a326e2bb-5a61-5c66-8dd3-6f54e9c21934
Statement by vincentmele, published 2026-12-30 04:49 UTC.
Proof used: accepted submission b2ec36cb-29a5-4523-a19c-b4e48c07cfa6 by vincentmele,
  submitted 2026-12-30 05:33 UTC, accepted 2026-12-30 05:36 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_euler.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_euler

namespace LarsenShiftedCarmichael

theorem p246n_euler : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ s : ℕ, 3 ≤ s → ∀ (a f : ℕ → ℝ) (B : Finset ℕ),
    a 1 = 1 → (∀ m n, m.Coprime n → a (m * n) = a m * a n) →
    (∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k}) →
    f 1 = 1 → (∀ m n, m.Coprime n → f (m * n) = f m * f n) →
    (∀ ℓ k, ℓ.Prime → 2 ≤ k → f (ℓ ^ k) = 0) →
    (∀ ℓ, ℓ.Prime → -1 ≤ f ℓ ∧ f ℓ ≤ (s : ℝ) - 1) →
    (∀ ℓ, ℓ.Prime → ℓ ∉ B → f ℓ = a ℓ - 1) → B.card ≤ 3 →
    ∃ h : ℕ → ℝ, (∀ q, 1 ≤ q → f q = ∑ x ∈ q.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, ((ArithmeticFunction.moebius y.1 : ℤ) : ℝ) * a y.2) * h x.2) ∧
      ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤
        Real.exp (A₁ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler

end LarsenShiftedCarmichael
