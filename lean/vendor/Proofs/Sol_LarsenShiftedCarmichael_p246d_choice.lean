/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246d_choice`, Prove2Me theorem acd4b078-9407-5b3b-a3f2-a2c1af94c1de
  https://prove2.me/theorems/acd4b078-9407-5b3b-a3f2-a2c1af94c1de
Submission 60875538-ea3d-4fea-9043-71db2f264727 by vincentmele,
  submitted 2026-12-30 01:46 UTC, accepted 2026-12-30 01:48 UTC.
Statement by vincentmele, published 2026-12-30 01:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_choice`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LinearSetReconciliation327_Main_Basic
import Theorems.Thm_LinearSetReconciliation327_Main_lemma_4_1

/-!
The choice of the `J` primes (Fact F10). A uniform `J`-subset `T` of a finite set `C` meets a fixed set `I` with
`|C ∩ I| ≤ |C|/4` in more than `J/2` points with probability at most `exp (-J/16)`: this is the Chernoff bound for the
hypergeometric distribution (`LinearSetReconciliation327.Main.lemma_4_1`, second part, with `k = J/2 ≥ 2μ`, `μ ≤ J/4`),
transported to `C` along a bijection `Fin |C| ≃ C`. A union bound over the sets `K k`, `k ∈ s`, gives the statement.
-/

open Finset

namespace P246dChoice

open Classical in
/-- One set `I`: the transport to `Fin N` and the Chernoff bound. -/
private theorem tail_one {ι : Type} (C I : Finset ι) (J : ℕ) (hJ : J ≤ C.card) (hI : ((C ∩ I).card : ℝ) ≤ (C.card : ℝ) / 4) :
    (((C.powersetCard J).filter fun T => (J : ℝ) / 2 < ((T ∩ I).card : ℝ)).card : ℝ) ≤
      Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by
  set N : ℕ := C.card with hN
  let f : Fin N ↪ ι :=
    ⟨fun i => ((C.equivFin.symm i : C) : ι), fun a b h => by
      have := Subtype.ext h
      exact C.equivFin.symm.injective this⟩
  have hCf : C = (univ : Finset (Fin N)).map f := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨C.equivFin ⟨x, hx⟩, by
        show ((C.equivFin.symm (C.equivFin ⟨x, hx⟩) : C) : ι) = x
        rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨i, rfl⟩
      exact (C.equivFin.symm i).2
  set I' : Finset (Fin N) := univ.filter (fun i => f i ∈ I) with hI'
  have hI'card : I'.card = (C ∩ I).card := by
    have : (C ∩ I) = I'.map f := by
      rw [hCf]
      ext x
      simp only [mem_inter, mem_map, hI', mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, hx⟩; exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, ha⟩
    rw [this, card_map]
  have hevent : ∀ S : Finset (Fin N), (S.map f ∩ I).card = (S ∩ I').card := by
    intro S
    have : S.map f ∩ I = (S ∩ I').map f := by
      ext x
      simp only [mem_inter, mem_map, hI', mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hx⟩
    rw [this, card_map]
  have hpc : C.powersetCard J = (powersetCard J (univ : Finset (Fin N))).map (Finset.mapEmbedding f).toEmbedding := by
    conv_lhs => rw [hCf]
    rw [Finset.powersetCard_map]
  have htot : ((C.powersetCard J).card : ℝ) = ((powersetCard J (univ : Finset (Fin N))).card : ℝ) := by
    rw [hpc, card_map]
  have hfil : (((C.powersetCard J).filter fun T => (J : ℝ) / 2 < ((T ∩ I).card : ℝ)).card : ℝ) =
      (((powersetCard J (univ : Finset (Fin N))).filter fun S => (J : ℝ) / 2 < ((S ∩ I').card : ℝ)).card : ℝ) := by
    rw [hpc, Finset.filter_map, card_map]
    congr 2
    apply Finset.filter_congr
    intro S _
    show (J : ℝ) / 2 < (((S.map f) ∩ I).card : ℝ) ↔ _
    rw [hevent]
  rw [hfil, htot]
  by_cases hz : I'.card = 0 ∨ J = 0
  · have : ((powersetCard J (univ : Finset (Fin N))).filter fun S => (J : ℝ) / 2 < ((S ∩ I').card : ℝ)) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro S hS
      rcases hz with h | h
      · have : S ∩ I' = ∅ := by
          rw [Finset.card_eq_zero] at h
          rw [h, inter_empty]
        rw [this]; simp; positivity
      · subst h
        have hS0 : S = ∅ := by
          have := (mem_powersetCard.1 hS).2
          exact Finset.card_eq_zero.1 this
        rw [hS0]; simp
    rw [this]; simp; positivity
  · push Not at hz
    have hNpos : 0 < N := by
      have : 0 < I'.card := Nat.pos_of_ne_zero hz.1
      have h2 : I'.card ≤ N := by
        have := card_le_univ I'
        simpa using this
      omega
    have hμ : 0 < (J : ℝ) * I'.card / N := by
      have h1 : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero hz.2
      have h2 : (0 : ℝ) < I'.card := by exact_mod_cast Nat.pos_of_ne_zero hz.1
      have h3 : (0 : ℝ) < N := by exact_mod_cast hNpos
      positivity
    have key := (LinearSetReconciliation327.Main.lemma_4_1 N J hJ I' hμ).2 ((J : ℝ) / 2) (by
      have hcard : (I'.card : ℝ) ≤ (N : ℝ) / 4 := by rw [hI'card]; exact hI
      have h3 : (0 : ℝ) < N := by exact_mod_cast hNpos
      have : (J : ℝ) * I'.card / N ≤ (J : ℝ) / 4 := by
        rw [div_le_iff₀ h3]
        have hJ0 : (0 : ℝ) ≤ J := by positivity
        nlinarith
      linarith)
    set tot : ℝ := ((powersetCard J (univ : Finset (Fin N))).card : ℝ) with htot'
    have htotpos : 0 < tot := by
      rw [htot']
      exact_mod_cast Finset.card_pos.2 (Finset.powersetCard_nonempty.2 (by simpa using hJ))
    have hPr : (((powersetCard J (univ : Finset (Fin N))).filter fun S => (J : ℝ) / 2 ≤ ((S ∩ I').card : ℝ)).card : ℝ)
        / tot ≤ Real.exp (-((J : ℝ) / 2 / 8)) := key
    rw [div_le_iff₀ htotpos] at hPr
    have hsub : (((powersetCard J (univ : Finset (Fin N))).filter fun S => (J : ℝ) / 2 < ((S ∩ I').card : ℝ)).card : ℝ) ≤
        (((powersetCard J (univ : Finset (Fin N))).filter fun S => (J : ℝ) / 2 ≤ ((S ∩ I').card : ℝ)).card : ℝ) := by
      apply Nat.cast_le.2
      apply Finset.card_le_card
      intro S hS
      simp only [mem_filter] at hS ⊢
      exact ⟨hS.1, hS.2.le⟩
    have e : -((J : ℝ) / 2 / 8) = -(J : ℝ) / 16 := by ring
    rw [e] at hPr
    exact hsub.trans hPr

open Classical in
private theorem solution_aux {ι κ : Type} (C : Finset ι) (J : ℕ) (hJ : J ≤ C.card) (s : Finset κ) (K : κ → Finset ι)
    (hK : ∀ k ∈ s, ((C ∩ K k).card : ℝ) ≤ (C.card : ℝ) / 4) :
    (((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ) ≤
      (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by
  have hsub : ((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)) ⊆
      s.biUnion (fun k => (C.powersetCard J).filter fun T => (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)) := by
    intro T hT
    simp only [mem_filter, mem_biUnion] at hT ⊢
    obtain ⟨h1, k, hk, h2⟩ := hT
    exact ⟨k, hk, h1, h2⟩
  calc (((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ)
      ≤ ((s.biUnion (fun k => (C.powersetCard J).filter fun T => (J : ℝ) / 2 < ((T ∩ K k).card : ℝ))).card : ℝ) :=
        Nat.cast_le.2 (card_le_card hsub)
    _ ≤ ∑ k ∈ s, (((C.powersetCard J).filter fun T => (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ k ∈ s, Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) :=
        Finset.sum_le_sum (fun k hk => tail_one C (K k) J hJ (hK k hk))
    _ = (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end P246dChoice

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_choice {ι κ : Type} (C : Finset ι) (J : ℕ) (hJ : J ≤ C.card) (s : Finset κ) (K : κ → Finset ι)
    (hK : ∀ k ∈ s, ((C ∩ K k).card : ℝ) ≤ (C.card : ℝ) / 4) :
    (((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ) ≤
      (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) :=
  P246dChoice.solution_aux C J hJ s K hK
