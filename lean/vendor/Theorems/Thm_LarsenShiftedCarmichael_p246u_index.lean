/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_index`, Prove2Me theorem 921bf0af-dc5c-5208-8941-3f19f95b018d
  https://prove2.me/theorems/921bf0af-dc5c-5208-8941-3f19f95b018d
Statement by vincentmele, published 2026-12-30 02:09 UTC.
Proof used: accepted submission 341883f2-c284-41a7-8492-06b3084fedcd by vincentmele,
  submitted 2026-12-30 02:10 UTC, accepted 2026-12-30 02:11 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_index.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_index`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_index

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_index (M : ℕ) (hM : 0 < M) (D : Finset ℕ) (η : ℝ)
    (hD : ∀ d ∈ D, Nat.Coprime d M)
    (hequi : ∀ c : ℕ, Nat.Coprime c M →
      ((D.filter fun d => d ≡ c [MOD M]).card : ℝ) ≤ (1 + η) * D.card / Nat.totient M)
    (k : ℕ) (hk : Nat.Coprime k M) (σ : ℤ) (G : Subgroup (ZMod M)ˣ) (p : ℕ) (hp : 0 < p)
    (hG : p ≤ G.index) :
    ((D.filter fun d => ∃ u ∈ G, (u : ZMod M) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)).card : ℝ) ≤
      (1 + η) * D.card / p := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_index

end LarsenShiftedCarmichael
