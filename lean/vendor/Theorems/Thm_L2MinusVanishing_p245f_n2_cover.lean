/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245f_n2_cover`, Prove2Me theorem 4f061b92-fa92-51bf-9fea-d7ec60b870f2
  https://prove2.me/theorems/4f061b92-fa92-51bf-9fea-d7ec60b870f2
Statement by vincentmele, published 2026-12-27 01:38 UTC.
Proof used: accepted submission 28d5856b-4bf2-4491-9d08-e16c1495c6c0 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245f_n2_cover.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245f_n2_cover`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245f_n2_cover

namespace L2MinusVanishing

open Classical in
theorem p245f_n2_cover (x : ℝ) (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card : ℝ) ≤
    x * ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245f_n2_cover

end L2MinusVanishing
