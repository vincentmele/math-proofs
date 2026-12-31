/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_pm_basic`, Prove2Me theorem 6bccb479-e747-5a58-aaa0-f20927e0259e
  https://prove2.me/theorems/6bccb479-e747-5a58-aaa0-f20927e0259e
Submission 68b30ca7-f51f-4d5b-9cdb-0ed7888cac75 by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:02 UTC.
Statement by vincentmele, published 2026-12-30 00:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_pm_basic`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Product measures on the subsets of a finite set: total mass and independence

For `Γ` finite and `p : α → ℝ`, the weight of `S ⊆ Γ` is `w(S) = ∏_{a ∈ Γ} (p a if a ∈ S, 1 − p a otherwise)`.
(1) `Σ_{S ⊆ Γ} w(S) = 1`. (2) If `B ⊆ Γ` and `g(S)` depends only on `S \ B`, then
`Σ_S w(S) [B ⊆ S] g(S) = (∏_{a ∈ B} p a) Σ_S w(S) g(S)`.
-/

namespace LarsenShiftedCarmichael

open Finset

/-- Splitting off one element `b ∉ Γ`. -/
private theorem p246r_pmsplit {α : Type*} [DecidableEq α] (p : α → ℝ) (b : α) (Γ : Finset α) (hb : b ∉ Γ)
    (f : Finset α → ℝ) :
    ∑ S ∈ (insert b Γ).powerset, (∏ a ∈ insert b Γ, if a ∈ S then p a else 1 - p a) * f S =
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
        ((1 - p b) * f S + p b * f (insert b S)) := by
  rw [Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ Γ := Finset.mem_powerset.1 hS
  have hbS : b ∉ S := fun h => hb (hS' h)
  rw [Finset.prod_insert hb, Finset.prod_insert hb]
  have hcongr : ∏ a ∈ Γ, (if a ∈ insert b S then p a else 1 - p a) =
      ∏ a ∈ Γ, (if a ∈ S then p a else 1 - p a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    simp [Finset.mem_insert, hab]
  rw [hcongr]
  simp only [hbS, if_false, Finset.mem_insert_self, if_true]
  ring

private theorem p246r_pmtotal {α : Type*} [DecidableEq α] (p : α → ℝ) (Γ : Finset α) :
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) = 1 := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert b Γ hb ih =>
    have := p246r_pmsplit p b Γ hb (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp only [sub_add_cancel, mul_one]
    exact ih

private theorem p246r_pmindep {α : Type*} [DecidableEq α] (p : α → ℝ) (Γ : Finset α) :
    ∀ (B : Finset α), B ⊆ Γ → ∀ (g : Finset α → ℝ), (∀ S, g S = g (S \ B)) →
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B ⊆ S then g S else 0) =
        (∏ a ∈ B, p a) * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * g S := by
  induction Γ using Finset.induction_on with
  | empty =>
    intro B hB g _
    have hB' : B = ∅ := Finset.subset_empty.1 hB
    subst hB'
    simp
  | insert b Γ hb ih =>
    intro B hB g hg
    rw [p246r_pmsplit p b Γ hb, p246r_pmsplit p b Γ hb]
    by_cases hbB : b ∈ B
    · -- `b ∈ B`
      set B' := B.erase b with hB'
      have hB'Γ : B' ⊆ Γ := by
        intro a ha
        have hab : a ≠ b := Finset.ne_of_mem_erase ha
        have := hB (Finset.mem_of_mem_erase ha)
        rcases Finset.mem_insert.1 this with h | h
        · exact absurd h hab
        · exact h
      have hgins : ∀ S, g (insert b S) = g S := by
        intro S
        rw [hg (insert b S), hg S]
        congr 1
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ hbB) h2
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, h2⟩
      have hg' : ∀ S, g S = g (S \ B') := by
        intro S
        rw [hg S, hg (S \ B')]
        congr 1
        ext a
        simp only [Finset.mem_sdiff, hB', Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun ⟨_, h3⟩ => h2 h3⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h1, h2⟩
      have hsub : ∀ S ∈ Γ.powerset, (B ⊆ S ↔ False) := by
        intro S hS
        have hbS : b ∉ S := fun h => hb (Finset.mem_powerset.1 hS h)
        exact ⟨fun h => hbS (h hbB), False.elim⟩
      have hsub2 : ∀ S ∈ Γ.powerset, (B ⊆ insert b S ↔ B' ⊆ S) := by
        intro S hS
        have hbS : b ∉ S := fun h => hb (Finset.mem_powerset.1 hS h)
        constructor
        · intro h a ha
          have hab : a ≠ b := Finset.ne_of_mem_erase ha
          rcases Finset.mem_insert.1 (h (Finset.mem_of_mem_erase ha)) with h1 | h1
          · exact absurd h1 hab
          · exact h1
        · intro h a ha
          by_cases hab : a = b
          · exact hab ▸ Finset.mem_insert_self b S
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.2 ⟨hab, ha⟩))
      have step : ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
            ((1 - p b) * (if B ⊆ S then g S else 0) + p b * (if B ⊆ insert b S then g (insert b S) else 0)) =
          p b * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B' ⊆ S then g S else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [if_neg (fun h => (hsub S hS).1 h), hgins S]
        simp only [hsub2 S hS]
        ring
      rw [step, ih B' hB'Γ g hg']
      have hprod : ∏ a ∈ B, p a = p b * ∏ a ∈ B', p a := by
        rw [hB', Finset.mul_prod_erase B p hbB]
      rw [hprod]
      have hsum : ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
            ((1 - p b) * g S + p b * g (insert b S)) =
          ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * g S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hgins S]
        ring
      rw [hsum]
      ring
    · -- `b ∉ B`
      have hBΓ : B ⊆ Γ := by
        intro a ha
        rcases Finset.mem_insert.1 (hB ha) with h | h
        · exact absurd (h ▸ ha) hbB
        · exact h
      have hsub2 : ∀ S, (B ⊆ insert b S ↔ B ⊆ S) := by
        intro S
        constructor
        · intro h a ha
          rcases Finset.mem_insert.1 (h ha) with h1 | h1
          · exact absurd (h1 ▸ ha) hbB
          · exact h1
        · intro h
          exact h.trans (Finset.subset_insert b S)
      have hg2 : ∀ S, g (insert b S) = g (insert b (S \ B)) := by
        intro S
        rw [hg (insert b S), hg (insert b (S \ B))]
        congr 1
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr ⟨h1, h2⟩, h2⟩
        · rintro ⟨h1 | ⟨h1, _⟩, h2⟩
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr h1, h2⟩
      have e1 := ih B hBΓ g hg
      have e2 := ih B hBΓ (fun S => g (insert b S)) (fun S => by
        show g (insert b S) = g (insert b (S \ B))
        exact hg2 S)
      have split : ∀ (h : Finset α → ℝ), ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
            ((1 - p b) * h S + p b * h (insert b S)) =
          (1 - p b) * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * h S +
            p b * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * h (insert b S) := by
        intro h
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
      rw [split, split]
      have e2' : ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
            (if B ⊆ insert b S then g (insert b S) else 0) =
          (∏ a ∈ B, p a) * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * g (insert b S) := by
        rw [← e2]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [hsub2 S]
      rw [e1, e2']
      ring

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_pm_basic {α : Type*} [DecidableEq α] (Γ : Finset α) (p : α → ℝ) :
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) = 1 ∧
    ∀ (B : Finset α), B ⊆ Γ → ∀ (g : Finset α → ℝ), (∀ S, g S = g (S \ B)) →
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B ⊆ S then g S else 0) =
        (∏ a ∈ B, p a) * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * g S :=
  ⟨p246r_pmtotal p Γ, p246r_pmindep p Γ⟩
