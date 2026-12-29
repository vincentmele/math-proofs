/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_comb`, Prove2Me theorem 91df7f57-0308-5663-9786-8a2a556ef862
  https://prove2.me/theorems/91df7f57-0308-5663-9786-8a2a556ef862
Statement by vincentmele, published 2026-12-27 01:58 UTC.
Proof used: accepted submission ef6aa087-2136-4742-9696-8b9211c0330c by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:07 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_comb.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_comb`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_bonf
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_comb

namespace L2MinusVanishing

open Classical in
theorem p245e_fl_comb (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X z : ℝ) (T : Finset ℕ)
    (blk : ℕ → ℕ) (J : ℕ) (mm : ℕ → ℕ) (Bd : ℕ → ℝ)
    (hT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ p ∈ P ∧ (p : ℝ) < z)
    (hJ : ∀ p ∈ T, blk p < J) (hmm : ∀ j, Even (mm j) ∧ 0 < mm j) (hBd : ∀ j, 1 ≤ Bd j)
    (hpB : ∀ p ∈ T, (p : ℝ) ≤ Bd (blk p)) :
    let B : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ mm j,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, ω p / p
    let B' : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ mm j - 1,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, ω p / p
    let Rs : ℝ := ∑ d ∈ (Finset.range (⌊∏ j ∈ Finset.range J, Bd j ^ mm j⌋₊ + 1)).filter
      (fun d => Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d|
    (siftedCount A P z : ℝ) ≤ X * ∏ j ∈ Finset.range J, B j + Rs ∧
      X * (∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i) -
        (2 * (J : ℝ) + 1) * Rs ≤ (siftedCount A P z : ℝ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_comb

end L2MinusVanishing
