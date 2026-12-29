/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245k_crt`, Prove2Me theorem 3223a617-4eb4-523b-9560-03c4a5082ca4
  https://prove2.me/theorems/3223a617-4eb4-523b-9560-03c4a5082ca4
Submission e6799f0e-453b-4da9-a987-f3dbd2911d2f by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC.
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245k_crt`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245KCrt

private lemma card_two (m M : ℕ) (hm : 0 < m) (hM : 0 < M) (h : Nat.Coprime m M) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((Finset.range (m * M)).filter (fun c => P (c % m) ∧ Q (c % M))).card =
      ((Finset.range m).filter P).card * ((Finset.range M).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun c _ => (c % m, c % M))
    (fun ab _ => (Nat.chineseRemainder h ab.1 ab.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hc ⊢
    exact ⟨⟨Nat.mod_lt _ hm, hc.2.1⟩, ⟨Nat.mod_lt _ hM, hc.2.2⟩⟩
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hab ⊢
    have hcr := (Nat.chineseRemainder h ab.1 ab.2).2
    have h1 : (Nat.chineseRemainder h ab.1 ab.2 : ℕ) % m = ab.1 := by
      rw [hcr.1]; exact Nat.mod_eq_of_lt hab.1.1
    have h2 : (Nat.chineseRemainder h ab.1 ab.2 : ℕ) % M = ab.2 := by
      rw [hcr.2]; exact Nat.mod_eq_of_lt hab.2.1
    refine ⟨Nat.chineseRemainder_lt_mul h _ _ hm.ne' hM.ne', ?_, ?_⟩
    · rw [h1]; exact hab.1.2
    · rw [h2]; exact hab.2.2
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    have hcr := (Nat.chineseRemainder h (c % m) (c % M)).2
    have hmod : (Nat.chineseRemainder h (c % m) (c % M) : ℕ) ≡ c [MOD m * M] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
      exact ⟨hcr.1.trans (Nat.mod_modEq c m), hcr.2.trans (Nat.mod_modEq c M)⟩
    exact Nat.ModEq.eq_of_lt_of_lt hmod (Nat.chineseRemainder_lt_mul h _ _ hm.ne' hM.ne') hc.1
  · intro ab hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    have hcr := (Nat.chineseRemainder h ab.1 ab.2).2
    refine Prod.ext ?_ ?_
    · show (Nat.chineseRemainder h ab.1 ab.2 : ℕ) % m = ab.1
      rw [hcr.1]; exact Nat.mod_eq_of_lt hab.1.1
    · show (Nat.chineseRemainder h ab.1 ab.2 : ℕ) % M = ab.2
      rw [hcr.2]; exact Nat.mod_eq_of_lt hab.2.1

private lemma crt_aux (I : Finset ℕ) :
    (∀ i ∈ I, 0 < i) → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime i j) → ∀ (A : ℕ → ℕ → Prop) [∀ i, DecidablePred (A i)],
    ((Finset.range (∏ i ∈ I, i)).filter (fun c : ℕ => ∀ i ∈ I, A i (c % i))).card =
      ∏ i ∈ I, ((Finset.range i).filter (A i)).card := by
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ A _
    simp
  | insert a I haI ih =>
    intro hpos hcop A _
    have hpos' : ∀ i ∈ I, 0 < i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hcop' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime i j :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have ha : 0 < a := hpos a (Finset.mem_insert_self _ _)
    have hM : 0 < ∏ i ∈ I, i := Finset.prod_pos hpos'
    have hco : Nat.Coprime a (∏ i ∈ I, i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (fun h => haI (h ▸ hi))
    rw [Finset.prod_insert haI, Finset.prod_insert haI, ← ih hpos' hcop' A]
    refine Eq.trans ?_ (card_two a (∏ i ∈ I, i) ha hM hco (A a) (fun b => ∀ i ∈ I, A i (b % i)))
    congr 1
    apply Finset.filter_congr
    intro c _
    rw [Finset.forall_mem_insert]
    apply and_congr_right'
    apply forall₂_congr
    intro i hi
    rw [Nat.mod_mod_of_dvd c (Finset.dvd_prod_of_mem _ hi)]

end P245KCrt

open P245KCrt in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245k_crt (I : Finset ℕ) (hI : ∀ i ∈ I, 0 < i) (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime i j)
    (A : ℕ → ℕ → Prop) :
    ((Finset.range (∏ i ∈ I, i)).filter (fun c : ℕ => ∀ i ∈ I, A i (c % i))).card =
      ∏ i ∈ I, ((Finset.range i).filter (A i)).card :=
  @crt_aux I hI hcop A (fun i => Classical.decPred _)
