/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.crtSet_card`, Prove2Me theorem 3cea5520-fefd-5725-81b9-c33f1dd2ac0a
  https://prove2.me/theorems/3cea5520-fefd-5725-81b9-c33f1dd2ac0a
Submission c015bb18-37f4-49b2-9d57-d797cc116106 by vincentmele,
  submitted 2026-12-21 22:35 UTC, accepted 2026-12-21 22:36 UTC.
Statement by vincentmele, published 2026-12-21 22:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_crtSet_card`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib

set_option maxSynthPendingDepth 3

-- from JointResidue1145.lean
namespace HughesCSP

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

noncomputable section

namespace JointResidue1145

/-- Chinese remainder theorem: `|crtSet T Ω| = ∏_{p ∈ T} |Ω p|`. -/
private theorem crtSet_card_hcsp_sol (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p)) :
    (crtSet T Ω).card = ∏ p ∈ T, (Ω p).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp [crtSet]
  | insert q T hq ih =>
    have hqp : q.Prime := hT q (mem_insert_self q T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
    set d := ∏ p ∈ T, p with hd_def
    have hd0 : d ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hT' p hp).ne_zero
    have hq0 : q ≠ 0 := hqp.ne_zero
    haveI : NeZero q := ⟨hq0⟩
    have hco : q.Coprime d := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hqp (hT' p hp)).mpr (fun h => hq (h ▸ hp))
    have hmodp : ∀ p ∈ T, ∀ r : ℕ, (((r % d : ℕ) : ZMod p)) = ((r : ℕ) : ZMod p) := by
      intro p hp r
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq r d).of_dvd (dvd_prod_of_mem _ hp)
    rw [prod_insert hq, ← ih hT']
    unfold crtSet
    rw [prod_insert hq, ← hd_def, ← card_product]
    refine card_bij' (fun r _ => (((r : ℕ) : ZMod q), r % d))
      (fun xs _ => (Nat.chineseRemainder hco xs.1.val xs.2 : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_range, forall_mem_insert] at hr
      simp only [mem_product, mem_filter, mem_range]
      refine ⟨hr.2.1, Nat.mod_lt _ (Nat.pos_of_ne_zero hd0), fun p hp => ?_⟩
      rw [hmodp p hp]; exact hr.2.2 p hp
    · intro xs hxs
      simp only [mem_product, mem_filter, mem_range] at hxs
      simp only [mem_filter, mem_range, forall_mem_insert]
      have hc := (Nat.chineseRemainder hco xs.1.val xs.2).prop
      refine ⟨Nat.chineseRemainder_lt_mul hco _ _ hq0 hd0, ?_, fun p hp => ?_⟩
      · have : ((Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) : ZMod q) = ((xs.1.val : ℕ) : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc.1
        rw [this, ZMod.natCast_zmod_val]; exact hxs.1
      · have : ((Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) : ZMod p) = ((xs.2 : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc.2.of_dvd (dvd_prod_of_mem _ hp))
        rw [this]; exact hxs.2.2 p hp
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      have hc := (Nat.chineseRemainder hco (((r : ℕ) : ZMod q)).val (r % d)).prop
      have h1 : (Nat.chineseRemainder hco (((r : ℕ) : ZMod q)).val (r % d) : ℕ) ≡ r [MOD q] := by
        refine hc.1.trans ?_
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have h2 : (Nat.chineseRemainder hco (((r : ℕ) : ZMod q)).val (r % d) : ℕ) ≡ r [MOD d] :=
        hc.2.trans (Nat.mod_modEq r d)
      have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩
      exact h3.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul hco _ _ hq0 hd0) hr.1
    · intro xs hxs
      simp only [mem_product, mem_filter, mem_range] at hxs
      have hc := (Nat.chineseRemainder hco xs.1.val xs.2).prop
      refine Prod.ext ?_ ?_
      · show ((Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) : ZMod q) = xs.1
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hc.1, ZMod.natCast_zmod_val]
      · show (Nat.chineseRemainder hco xs.1.val xs.2 : ℕ) % d = xs.2
        have := hc.2
        unfold Nat.ModEq at this
        rw [this, Nat.mod_eq_of_lt hxs.2.1]

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_crtSet_card : type_of% @HughesCSP.JointResidue1145.crtSet_card_hcsp_sol := @HughesCSP.JointResidue1145.crtSet_card_hcsp_sol
