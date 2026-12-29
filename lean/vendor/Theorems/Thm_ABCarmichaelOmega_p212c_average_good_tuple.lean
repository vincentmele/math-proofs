/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212c_average_good_tuple`, Prove2Me theorem 6dd23155-f078-529a-9022-77dcdbcad113
  https://prove2.me/theorems/6dd23155-f078-529a-9022-77dcdbcad113
Statement by vincentmele, published 2026-12-25 00:32 UTC.
Proof used: accepted submission de5d2c17-6162-47ef-9f20-65e21f59429a by vincentmele,
  submitted 2026-12-25 00:41 UTC, accepted 2026-12-25 00:42 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212c_average_good_tuple.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212c_average_good_tuple`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212c_average_good_tuple
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

theorem p212c_average_good_tuple (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (F : (Fin k → ℕ) → ℝ) (hF0 : ∀ t : Fin k → ℕ, (∀ i, t i ∈ Qs) → 0 ≤ F t)
    (M : ℝ) (hM : 0 ≤ M)
    (hsum : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qs), F t ≤
      M * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k)) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧ F qs ≤ 3 / 2 * M * (0.71 : ℝ) ^ k := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212c_average_good_tuple

end ABCarmichaelOmega
