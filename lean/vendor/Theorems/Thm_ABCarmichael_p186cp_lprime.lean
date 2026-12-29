/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_lprime`, Prove2Me theorem f20b228e-4097-51ba-b159-930f84624ef8
  https://prove2.me/theorems/f20b228e-4097-51ba-b159-930f84624ef8
Statement by vincentmele, published 2026-12-23 04:46 UTC.
Proof used: accepted submission 08165465-fdff-4529-b051-24b72c150c84 by vincentmele,
  submitted 2026-12-23 04:54 UTC, accepted 2026-12-23 04:55 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_lprime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_lprime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_lprime
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_lprime (c : ℕ) (a : ℤ) (w M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀w : Nat.Coprime M₀ w)
    (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hP : ∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * p - a).natAbs w)
    (hq : ∀ j, ((c : ℤ) * qs j - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * qs j - a).natAbs w)
    (L L' : ℕ) (hL : L = P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs))
    (hL' : L' = Nat.lcm (Nat.lcm M₀ L)
      ((Finset.univ : Finset (Fin k)).lcm (fun j => ((c : ℤ) * qs j - a).natAbs))) :
    0 < L' ∧ Nat.Coprime L' w ∧ M₀ ∣ L' ∧
    (∀ p ∈ P, ((c : ℤ) * p - a) ∣ (L' : ℤ)) ∧ (∀ j, ((c : ℤ) * qs j - a) ∣ (L' : ℤ)) ∧
    L' ≤ M₀ * L * ∏ j, ((c : ℤ) * qs j - a).natAbs ∧
    (∀ r : ℕ, r.Prime → ¬ r ∣ M₀ → ¬ r ∣ L → (∀ j, ¬ r ∣ ((c : ℤ) * qs j - a).natAbs) →
      Nat.Coprime r L') := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_lprime

end ABCarmichael
