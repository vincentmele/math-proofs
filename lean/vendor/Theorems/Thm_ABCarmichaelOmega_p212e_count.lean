/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_count`, Prove2Me theorem d1506d05-1760-55f3-9c85-b9d0380c2a46
  https://prove2.me/theorems/d1506d05-1760-55f3-9c85-b9d0380c2a46
Statement by vincentmele, published 2026-12-25 00:39 UTC.
Proof used: accepted submission 1118be16-d90d-4614-8e9f-d8aebe6654cb by vincentmele,
  submitted 2026-12-25 01:03 UTC, accepted 2026-12-25 01:03 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_count
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (g : ℤ) (R : ℕ) (hRk : k ≤ R) (p : ℝ) (hp : p ≤ subsetProductSizeProb P' qs ρ L g R) :
    p * 2 ^ k * (ρ⁻¹) ^ (R - k) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L) = (g : ZMod L) ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_count

end ABCarmichaelOmega
