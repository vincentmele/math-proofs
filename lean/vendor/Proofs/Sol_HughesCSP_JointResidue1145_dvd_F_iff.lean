/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.dvd_F_iff`, Prove2Me theorem d915360f-4095-5cb5-bf1d-3f6f42fae5df
  https://prove2.me/theorems/d915360f-4095-5cb5-bf1d-3f6f42fae5df
Submission 990d9428-315d-47dc-ad27-a9f4b4ab62ac by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC.
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_dvd_F_iff`;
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

/-- `d ∣ F n` for squarefree `d ∣ ∏ S` iff `n` is forbidden at every prime of `d`. -/
private theorem dvd_F_iff_hcsp_sol (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p)) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) (n : ℕ) :
    d ∣ F S Ω n ↔ ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (product_squarefree S hS)
  have hT : ∀ p ∈ S.filter (fun p => ((n : ℕ) : ZMod p) ∈ Ω p), p.Prime :=
    fun p hp => hS p (mem_filter.mp hp).1
  have hF0 : F S Ω n ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero
  constructor
  · intro h p hp
    have h1 := Nat.primeFactors_mono h hF0 hp
    rw [F, Nat.primeFactors_prod hT] at h1
    exact (mem_filter.mp h1).2
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hsq, F]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => mem_filter.mpr ⟨?_, h p hp⟩
    exact prime_mem_of_dvd hS (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hd)

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_dvd_F_iff : type_of% @HughesCSP.JointResidue1145.dvd_F_iff_hcsp_sol := @HughesCSP.JointResidue1145.dvd_F_iff_hcsp_sol
