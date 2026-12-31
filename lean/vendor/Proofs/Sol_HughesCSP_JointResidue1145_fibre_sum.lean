/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.JointResidue1145.fibre_sum`, Prove2Me theorem 819938ad-931f-5da4-9504-3772ce0510e2
  https://prove2.me/theorems/819938ad-931f-5da4-9504-3772ce0510e2
Submission 12a45483-a1d3-44ee-963c-902598f96bce by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC.
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_JointResidue1145_fibre_sum`;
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

/-- Fibre identity: a sum over the image with fibre weights is a sum over the interval. -/
private theorem fibre_sum_hcsp_sol (S : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) (Y1 Y2 : ℕ) (G : ℕ → Prop) [DecidablePred G] :
    (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
        if G m then (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) =
      (((Ioc Y1 Y2).filter (fun n => G (F S Ω n))).card : ℝ) := by
  rw [card_eq_sum_card_image (F S Ω) ((Ioc Y1 Y2).filter (fun n => G (F S Ω n)))]
  push_cast
  rw [← sum_filter]
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    rw [mem_filter] at hn ⊢
    exact ⟨mem_image_of_mem _ hn.1, hn.2⟩
  · intro m hm
    rw [mem_sdiff, mem_filter] at hm
    obtain ⟨⟨hmi, hG⟩, hns⟩ := hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hmi
    exact absurd (mem_image_of_mem _ (mem_filter.mpr ⟨hn, hG⟩)) hns
  · intro m hm
    obtain ⟨n0, hn0, rfl⟩ := mem_image.mp hm
    have hG : G (F S Ω n0) := (mem_filter.mp hn0).2
    congr 2
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hn, -⟩, h⟩; exact ⟨hn, h⟩
    · rintro ⟨hn, h⟩; exact ⟨⟨hn, by rw [h]; exact hG⟩, h⟩

end JointResidue1145
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_JointResidue1145_fibre_sum : type_of% @HughesCSP.JointResidue1145.fibre_sum_hcsp_sol := @HughesCSP.JointResidue1145.fibre_sum_hcsp_sol
