/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.siftedSum_eq`, Prove2Me theorem 2793336d-02ec-5a17-aa9e-9776bbcd0453
  https://prove2.me/theorems/2793336d-02ec-5a17-aa9e-9776bbcd0453
Submission 4746217a-35f8-43b7-88c7-b0e8d27db363 by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC.
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_siftedSum_eq`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Theorems.Thm_HughesCSP_JointResidue1145_fibre_sum
import Mathlib

set_option maxSynthPendingDepth 3

-- from JointResidue1145.lean
namespace HughesCSP

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

noncomputable section

namespace JointResidue1145

/-- `siftedSum` is the number of `n ∈ (Y1, Y2]` in no forbidden class. -/
private theorem siftedSum_eq_hcsp_sol (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).siftedSum =
      (((Ioc Y1 Y2).filter (fun n => ∀ p ∈ S, ((n : ℕ) : ZMod p) ∉ Ω p)).card : ℝ) := by
  show (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
      if Nat.Coprime (∏ p ∈ S, p) m then
        (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) = _
  rw [fibre_sum S Ω Y1 Y2 (fun m => Nat.Coprime (∏ p ∈ S, p) m)]
  congr 2
  ext n
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hco p hp hpn
    have hpF : p ∣ F S Ω n := dvd_prod_of_mem _ (mem_filter.mpr ⟨hp, hpn⟩)
    have h1 : p ∣ Nat.gcd (∏ q ∈ S, q) (F S Ω n) := Nat.dvd_gcd (dvd_prod_of_mem _ hp) hpF
    rw [hco.gcd_eq_one] at h1
    exact (hS p hp).one_lt.ne' (Nat.dvd_one.mp h1)
  · intro h
    have : S.filter (fun p => ((n : ℕ) : ZMod p) ∈ Ω p) = ∅ :=
      filter_eq_empty_iff.mpr fun p hp => h p hp
    rw [F, this, prod_empty]
    exact Nat.coprime_one_right _

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_siftedSum_eq : type_of% @HughesCSP.JointResidue1145.siftedSum_eq_hcsp_sol := @HughesCSP.JointResidue1145.siftedSum_eq_hcsp_sol
