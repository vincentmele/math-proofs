/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.abs_rem_le`, Prove2Me theorem 05b18d8b-d1bd-534a-a7a3-93ae5b8a2bf1
  https://prove2.me/theorems/05b18d8b-d1bd-534a-a7a3-93ae5b8a2bf1
Submission 0296a541-c6fc-44b8-9909-d8843a7aef55 by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC.
Statement by vincentmele, published 2026-12-21 22:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_abs_rem_le`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Theorems.Thm_HughesCSP_JointResidue1145_crtSet_card
import Theorems.Thm_HughesCSP_JointResidue1145_dvd_F_iff
import Theorems.Thm_HughesCSP_JointResidue1145_fibre_sum
import Theorems.Thm_HughesCSP_JointResidue1145_set_error
import Mathlib

set_option maxSynthPendingDepth 3

-- from JointResidue1145.lean
namespace HughesCSP

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

noncomputable section

namespace JointResidue1145

/-- `multSum d` counts the `n ∈ (Y1, Y2]` forbidden at every prime of `d` (for `d ∣ ∏ S`). -/
private theorem multSum_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) :
    (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).multSum d =
      (((Ioc Y1 Y2).filter (fun n => ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p)).card : ℝ) := by
  show (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
      if d ∣ m then (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) = _
  rw [fibre_sum S Ω Y1 Y2 (fun m => d ∣ m)]
  congr 2
  ext n
  simp only [mem_filter]
  rw [dvd_F_iff S hS Ω hd n]

/-- The remainder bound: `|rem d| ≤ ∏_{p ∣ d} |Ω p|` for `d ∣ ∏ S`. -/
private theorem abs_rem_le_hcsp_sol (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) :
    |(residueSieve S hS Ω hpos hlt Y1 Y2 D hD).rem d| ≤ ∏ p ∈ d.primeFactors, ((Ω p).card : ℝ) := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (product_squarefree S hS)
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hT : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  -- the count is a residue-set count modulo d
  have hcount : ((Ioc Y1 Y2).filter (fun n => ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p)) =
      (Ioc Y1 Y2).filter (fun n => n % d ∈ crtSet d.primeFactors Ω) := by
    ext n
    simp only [mem_filter, crtSet, mem_range, hdprod]
    refine and_congr_right fun _ => ?_
    have hm : ∀ p ∈ d.primeFactors, (((n % d : ℕ) : ZMod p)) = ((n : ℕ) : ZMod p) := by
      intro p hp
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq n d).of_dvd (Nat.dvd_of_mem_primeFactors hp)
    constructor
    · intro h
      exact ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hd0), fun p hp => (hm p hp).symm ▸ h p hp⟩
    · rintro ⟨-, h⟩ p hp
      exact hm p hp ▸ h p hp
  have hcard := crtSet_card d.primeFactors hT Ω
  have hsub : crtSet d.primeFactors Ω ⊆ range d := by
    intro r hr; rw [crtSet, hdprod] at hr; exact (mem_filter.mp hr).1
  have hdR : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by rw [← Nat.cast_prod, hdprod]
  have hnu : (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).nu d =
      ((crtSet d.primeFactors Ω).card : ℝ) / d := by
    show nuFun Ω d = _
    rw [nuFun, ArithmeticFunction.prodPrimeFactors_apply hd0, prod_div_distrib, hcard, ← hdR]
    push_cast
    rfl
  have herr := set_error Y1 Y2 d (Nat.pos_of_ne_zero hd0) (crtSet d.primeFactors Ω) hsub
  rw [Sieve.rem, multSum_eq S hS Ω hpos hlt Y1 Y2 D hD hd, hcount, hnu]
  show |_ - _ / _ * ((Y2 - Y1 : ℕ) : ℝ)| ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  calc _ ≤ ((crtSet d.primeFactors Ω).card : ℝ) := herr
    _ = _ := by rw [hcard]; push_cast; rfl

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_abs_rem_le : type_of% @HughesCSP.JointResidue1145.abs_rem_le_hcsp_sol := @HughesCSP.JointResidue1145.abs_rem_le_hcsp_sol
