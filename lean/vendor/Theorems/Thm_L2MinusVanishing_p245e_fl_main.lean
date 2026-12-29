/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_main`, Prove2Me theorem 1918fba7-a150-50f7-987a-090fce3aa619
  https://prove2.me/theorems/1918fba7-a150-50f7-987a-090fce3aa619
Statement by vincentmele, published 2026-12-27 02:00 UTC.
Proof used: accepted submission e581e4a6-acce-4d32-9b56-89c3ce9f8abb by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:09 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_main.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_main`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_bonf
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_main

namespace L2MinusVanishing

theorem p245e_fl_main (T : Finset ℕ) (blk : ℕ → ℕ) (J : ℕ) (x : ℕ → ℝ) (A₁ G : ℝ) (m : ℕ)
    (hA₁ : 1 ≤ A₁) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1 - 1 / A₁) (hJ : ∀ p ∈ T, blk p < J)
    (hg : ∀ j, ∑ p ∈ T.filter (fun p => blk p = j), x p ≤ G)
    (hm : Even m ∧ 0 < m) (hG : 0 ≤ G) (hr : Real.exp 1 * G / m ≤ 1 / 2)
    (hE : 4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m ≤ 1) :
    let B : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ m * 2 ^ j,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p
    let B' : ℕ → ℝ := fun j =>
      ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ m * 2 ^ j - 1,
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p
    let W : ℝ := ∏ p ∈ T, (1 - x p)
    let Er : ℝ := 4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m
    |∏ j ∈ Finset.range J, B j - W| ≤ Real.exp 1 * Er * W ∧
      |∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i - W| ≤
        Real.exp 1 * Er * W := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_main

end L2MinusVanishing
