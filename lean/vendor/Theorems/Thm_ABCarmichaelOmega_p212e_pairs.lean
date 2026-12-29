/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_pairs`, Prove2Me theorem c5710baa-7f7f-5ae2-95bd-751ba7821cdb
  https://prove2.me/theorems/c5710baa-7f7f-5ae2-95bd-751ba7821cdb
Statement by vincentmele, published 2026-12-25 00:38 UTC.
Proof used: accepted submission 9cc8a6de-48bb-4a0e-a697-ab1048d21b4e by vincentmele,
  submitted 2026-12-25 01:02 UTC, accepted 2026-12-25 01:03 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_pairs.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_pairs`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_pairs
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_pairs (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (x : ℝ) (R : ℕ) (P' : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hqs : Function.Injective qs) (L' : ℕ) (g : ℤ)
    (hP' : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        (((c : ℤ) * r - a) ∣ (L' : ℤ)))
    (hM : M₀ ∣ L') (hg : (L' : ℤ) ∣ v * g - u) :
    ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) ≤
      ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_pairs

end ABCarmichaelOmega
