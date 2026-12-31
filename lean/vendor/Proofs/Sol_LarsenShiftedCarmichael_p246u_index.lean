/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_index`, Prove2Me theorem 921bf0af-dc5c-5208-8941-3f19f95b018d
  https://prove2.me/theorems/921bf0af-dc5c-5208-8941-3f19f95b018d
Submission 341883f2-c284-41a7-8492-06b3084fedcd by vincentmele,
  submitted 2026-12-30 02:10 UTC, accepted 2026-12-30 02:11 UTC.
Statement by vincentmele, published 2026-12-30 02:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_index`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Lemma 4.4 of the source, abstract form

If `𝒟` is a set of units modulo `M` in which every unit class holds at most `(1 + η)|𝒟|/φ(M)` elements, `k` is a
unit modulo `M` and `G` is a subgroup of `(ℤ/Mℤ)ˣ` of index at least `p`, then at most `(1 + η)|𝒟|/p` elements
`d ∈ 𝒟` have `dk + σ ∈ G`. The map `c ↦ ck + σ` is injective on residues, so at most `|G| ≤ φ(M)/p` unit classes
`c` have `ck + σ ∈ G`.
-/

namespace P246uIndex

open Finset

private lemma card_G_le (M : ℕ) [NeZero M] (G : Subgroup (ZMod M)ˣ) (p : ℕ) (hG : p ≤ G.index) :
    Nat.card G * p ≤ Nat.totient M := by
  have h1 := G.card_mul_index
  have h2 : Nat.card (ZMod M)ˣ = Nat.totient M := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [h2] at h1
  calc Nat.card G * p ≤ Nat.card G * G.index := Nat.mul_le_mul_left _ hG
    _ = _ := h1

private lemma zcast_eq (M c k : ℕ) (σ : ℤ) :
    ((((c * k : ℕ) : ℤ) + σ : ℤ) : ZMod M) = (c : ZMod M) * (k : ZMod M) + (σ : ZMod M) := by
  rw [Int.cast_add, Int.cast_natCast, Nat.cast_mul]

private lemma S_le (M : ℕ) [NeZero M] (k : ℕ) (hk : Nat.Coprime k M) (σ : ℤ) (G : Subgroup (ZMod M)ˣ)
    (S : Finset ℕ) (hS : ∀ c ∈ S, c < M ∧ ∃ u ∈ G, (u : ZMod M) = ((((c * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)) :
    S.card ≤ Nat.card G := by
  classical
  have hinj : Set.InjOn (fun c : ℕ => ((((c * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)) S := by
    intro c hc c' hc' he
    have he2 : (c : ZMod M) * (k : ZMod M) + (σ : ZMod M) = (c' : ZMod M) * (k : ZMod M) + (σ : ZMod M) := by
      rw [← zcast_eq, ← zcast_eq]; exact he
    have he' : ((c : ZMod M)) * (k : ZMod M) = (c' : ZMod M) * (k : ZMod M) := add_right_cancel he2
    have hc1 := (hS c hc).1
    have hc1' := (hS c' hc').1
    have hku : IsUnit (k : ZMod M) := (ZMod.isUnit_iff_coprime k M).2 hk
    have hcc : (c : ZMod M) = (c' : ZMod M) := hku.mul_left_injective he'
    have := (ZMod.natCast_eq_natCast_iff' c c' M).1 hcc
    rwa [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc1'] at this
  have h1 : S.card ≤ ((Finset.univ : Finset (ZMod M)).filter (fun z => ∃ u ∈ G, (u : ZMod M) = z)).card :=
    Finset.card_le_card_of_injOn (fun c : ℕ => ((((c * k : ℕ) : ℤ) + σ : ℤ) : ZMod M))
      (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hS c hc).2⟩) hinj
  have h2 : ((Finset.univ : Finset (ZMod M)).filter (fun z => ∃ u ∈ G, (u : ZMod M) = z)).card ≤
      Nat.card G := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_surjective (fun u : G => (⟨((u : (ZMod M)ˣ) : ZMod M), u, u.2, rfl⟩ :
      {z : ZMod M // ∃ u ∈ G, (u : ZMod M) = z}))
    rintro ⟨z, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  exact h1.trans h2

/-- The counting step, with the admissible residues `S` as a parameter. -/
private lemma count_le (M : ℕ) (D S : Finset ℕ) (P : ℕ → Prop) {hP : DecidablePred P} (B : ℝ) (hB0 : 0 ≤ B)
    (hequi : ∀ c ∈ S, ((D.filter fun d => d ≡ c [MOD M]).card : ℝ) ≤ B)
    (hmem : ∀ d ∈ D, P d → d % M ∈ S) :
    ((D.filter P).card : ℝ) ≤ S.card * B := by
  have hsub : D.filter P ⊆ S.biUnion (fun c => D.filter (fun d => d ≡ c [MOD M])) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_biUnion]
    exact ⟨d % M, hmem d hd.1 hd.2, Finset.mem_filter.2 ⟨hd.1, (Nat.mod_modEq d M).symm⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := S) (t := fun c => D.filter (fun d => d ≡ c [MOD M]))
  have h3 : (∑ c ∈ S, ((D.filter fun d => d ≡ c [MOD M]).card : ℝ)) ≤ ∑ c ∈ S, B :=
    Finset.sum_le_sum hequi
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h12 : ((D.filter P).card : ℝ) ≤ ((∑ c ∈ S, (D.filter fun d => d ≡ c [MOD M]).card : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h2
  rw [Nat.cast_sum] at h12
  exact h12.trans h3

private lemma final_ineq (S φ p : ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hφ : 0 < φ) (hp : 0 < p) (hS : S * p ≤ φ) :
    S * (B / φ) ≤ B / p := by
  rw [div_eq_mul_inv B φ, div_eq_mul_inv B p]
  have : S ≤ φ / p := by rw [le_div_iff₀ hp]; exact hS
  calc S * (B * φ⁻¹) ≤ (φ / p) * (B * φ⁻¹) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = B * p⁻¹ := by field_simp

end P246uIndex

open P246uIndex Finset in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_index (M : ℕ) (hM : 0 < M) (D : Finset ℕ) (η : ℝ)
    (hD : ∀ d ∈ D, Nat.Coprime d M)
    (hequi : ∀ c : ℕ, Nat.Coprime c M →
      ((D.filter fun d => d ≡ c [MOD M]).card : ℝ) ≤ (1 + η) * D.card / Nat.totient M)
    (k : ℕ) (hk : Nat.Coprime k M) (σ : ℤ) (G : Subgroup (ZMod M)ˣ) (p : ℕ) (hp : 0 < p)
    (hG : p ≤ G.index) :
    ((D.filter fun d => ∃ u ∈ G, (u : ZMod M) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)).card : ℝ) ≤
      (1 + η) * D.card / p := by
  have hB0 : 0 ≤ (1 + η) * D.card / Nat.totient M :=
    le_trans (by positivity) (hequi 1 (Nat.coprime_one_left M))
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range M).filter (fun c => Nat.Coprime c M ∧
      ∃ u ∈ G, (u : ZMod M) = ((((c * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)) := ⟨_, rfl⟩
  have hSmem : ∀ c ∈ S, c < M ∧ ∃ u ∈ G, (u : ZMod M) = ((((c * k : ℕ) : ℤ) + σ : ℤ) : ZMod M) := by
    intro c hc
    rw [hS] at hc
    have := Finset.mem_filter.1 hc
    exact ⟨Finset.mem_range.1 this.1, this.2.2⟩
  have hmem : ∀ d ∈ D, (∃ u ∈ G, (u : ZMod M) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)) →
      d % M ∈ S := by
    intro d hd hP
    rw [hS, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hM, (ZMod.coprime_mod_iff_coprime d M).2 (hD d hd), ?_⟩
    obtain ⟨u, hu, he⟩ := hP
    refine ⟨u, hu, ?_⟩
    rw [he, zcast_eq, zcast_eq, ZMod.natCast_mod]
  have hcard1 : ((D.filter fun d => ∃ u ∈ G, (u : ZMod M) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)).card : ℝ) ≤
      S.card * ((1 + η) * D.card / Nat.totient M) :=
    count_le M D S _ _ hB0 (fun c hc => by
      rw [hS] at hc; exact hequi c (Finset.mem_filter.1 hc).2.1) hmem
  have hphi : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.2 hM
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  haveI : NeZero M := ⟨hM.ne'⟩
  have hScard := S_le M k hk σ G S hSmem
  have hGp := card_G_le M G p hG
  have hSp : (S.card : ℝ) * p ≤ Nat.totient M := by
    have : S.card * p ≤ Nat.totient M := (Nat.mul_le_mul_right p hScard).trans hGp
    exact_mod_cast this
  have hX0 : 0 ≤ (1 + η) * D.card := by
    have := mul_nonneg hB0 hphi.le
    rwa [div_mul_cancel₀ _ hphi.ne'] at this
  have hfin := final_ineq (S.card : ℝ) (Nat.totient M) p ((1 + η) * D.card) hX0 hphi hpR hSp
  exact hcard1.trans hfin
