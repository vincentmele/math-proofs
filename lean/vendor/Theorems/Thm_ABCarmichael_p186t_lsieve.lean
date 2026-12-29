/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186t_lsieve`, Prove2Me theorem 0865a066-8a0b-5d8f-894a-7b520353a361
  https://prove2.me/theorems/0865a066-8a0b-5d8f-894a-7b520353a361
Statement by vincentmele, published 2026-12-23 09:03 UTC.
Proof used: accepted submission 1c799970-664f-468a-8b6b-175de0c2cf2d by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186t_lsieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 09:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186t_lsieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_lsieve

namespace ABCarmichael

theorem p186t_lsieve (K : ℕ) (hK : 1 ≤ K) (c : ℤ) (Q : ℝ) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ioc M (M + N))
    (hs : ∀ m ∈ A, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Q → ¬ p ∣ K → ¬ (p : ℤ) ∣ c + K * m) :
    (A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
      1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) ≤ 1 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_lsieve

end ABCarmichael
