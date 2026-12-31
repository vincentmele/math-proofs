/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_local_sum`, Prove2Me theorem 826f8d59-4624-556c-97e0-e668c07ffb1b
  https://prove2.me/theorems/826f8d59-4624-556c-97e0-e668c07ffb1b
Submission 95ef7e00-697a-4874-80b0-8ca97ca8adef by vincentmele,
  submitted 2026-12-30 04:32 UTC, accepted 2026-12-30 04:33 UTC.
Statement by vincentmele, published 2026-12-30 04:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_local_sum`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Proof of `LarsenShiftedCarmichael.p246n_local_sum`: for a prime `ℓ`, `s ≥ 1` and integers `a, b`,
`∑_{χ mod ℓ, χ ≠ 1, χ^s = 1} χ(a) conj χ(b) = #{z : z^s = a b^(s-1)} - 1`.
Duality for the subgroup of `s`-th powers of `(ZMod ℓ)ˣ`: the characters with `χ^s = 1` are its annihilator. -/

namespace LarsenShiftedCarmichael.P246nLS

open Classical

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- the subgroup of `s`-th powers of `(ZMod ℓ)ˣ` -/
private noncomputable abbrev ls_H (s : ℕ) : Subgroup (ZMod ℓ)ˣ := (powMonoidHom s : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).range

private lemma ls_mem_iff (s : ℕ) (χ : DirichletCharacter ℂ ℓ) :
    χ ^ s = 1 ↔ ∀ m ∈ ls_H (ℓ := ℓ) s, χ m = 1 := by
  constructor
  · rintro h m ⟨g, rfl⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow, ← MulChar.pow_apply_coe, h,
      MulChar.one_apply_coe]
  · intro h
    rw [MulChar.eq_one_iff]
    intro a
    rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val]
    exact h _ ⟨a, rfl⟩

/-- `z ↦ unit` identifies the `s`-th roots of a unit in `ZMod ℓ` with those in `(ZMod ℓ)ˣ`. -/
private noncomputable def ls_eqv (s : ℕ) (hs : s ≠ 0) (u : (ZMod ℓ)ˣ) :
    {z : ZMod ℓ // z ^ s = u} ≃ {g : (ZMod ℓ)ˣ // g ^ s = u} where
  toFun z := ⟨((isUnit_pow_iff hs).mp (by rw [z.2]; exact u.isUnit)).unit, by
    ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, z.2]⟩
  invFun g := ⟨(g.1 : ZMod ℓ), by rw [← Units.val_pow_eq_pow_val, g.2]⟩
  left_inv z := by
    ext
    simp
  right_inv g := by
    ext
    simp

private lemma ls_card_ker_eq_index (s : ℕ) :
    Nat.card (powMonoidHom s : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker = (ls_H (ℓ := ℓ) s).index := by
  have h1 := Subgroup.card_mul_index (ls_H (ℓ := ℓ) s)
  have h2 := Subgroup.card_mul_index (powMonoidHom s : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker
  rw [Subgroup.index_ker] at h2
  have hpos : 0 < Nat.card (ls_H (ℓ := ℓ) s) := Nat.card_pos
  have : Nat.card (powMonoidHom s : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).ker * Nat.card (ls_H (ℓ := ℓ) s) =
      Nat.card (ls_H (ℓ := ℓ) s) * (ls_H (ℓ := ℓ) s).index := by
    rw [h1]
    exact h2
  rw [mul_comm] at this
  exact Nat.eq_of_mul_eq_mul_left hpos this

private lemma ls_card_roots (s : ℕ) (hs : s ≠ 0) (u : (ZMod ℓ)ˣ) :
    Nat.card {z : ZMod ℓ // z ^ s = u} = if u ∈ ls_H (ℓ := ℓ) s then (ls_H (ℓ := ℓ) s).index else 0 := by
  rw [Nat.card_congr (ls_eqv s hs u)]
  split_ifs with hu
  · obtain ⟨v, rfl⟩ := hu
    rw [← ls_card_ker_eq_index]
    apply Nat.card_congr
    exact {
      toFun := fun g => ⟨g.1 * v⁻¹, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, g.2, powMonoidHom_apply, inv_pow,
          mul_inv_cancel]⟩
      invFun := fun k => ⟨k.1 * v, by
        have hk := MonoidHom.mem_ker.mp k.2
        rw [powMonoidHom_apply] at hk
        rw [mul_pow, hk, one_mul, powMonoidHom_apply]⟩
      left_inv := fun g => by
        ext
        simp
      right_inv := fun k => by
        ext
        simp }
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨g, hg⟩
    exact hu ⟨g, hg⟩

private lemma ls_sum_units (s : ℕ) (hs : s ≠ 0) (u : (ZMod ℓ)ˣ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1), χ (u : ZMod ℓ) =
      (Nat.card {z : ZMod ℓ // z ^ s = u} : ℂ) := by
  set H := ls_H (ℓ := ℓ) s with hH
  set X := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod ℓ) ℂ H).ofDual with hX
  have hmemX : ∀ χ : DirichletCharacter ℂ ℓ, χ ∈ X ↔ χ ^ s = 1 := by
    intro χ
    rw [hX, MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff, ls_mem_iff]
  have hcardF : ((Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1)).card =
      H.index := by
    have h1 : Nat.card X = H.index := MulChar.card_subgroupOrderIsoSubgroupMulChar
    rw [← h1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun χ => (hmemX χ).symm))
  rw [ls_card_roots s hs u]
  split_ifs with hu
  · have : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1),
        χ (u : ZMod ℓ) = 1 := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ
      exact (ls_mem_iff s χ).mp hχ.2 u hu
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcardF, nsmul_eq_mul, mul_one]
  · have hsymm : u ∈ (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod ℓ) ℂ).symm (OrderDual.toDual X) ↔
        ∀ χ ∈ X, χ (u : ZMod ℓ) = 1 := MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
    rw [hX, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] at hsymm
    have hex : ∃ χ₀ ∈ X, χ₀ (u : ZMod ℓ) ≠ 1 := by
      by_contra hne
      push_neg at hne
      exact hu (hsymm.mpr hne)
    obtain ⟨χ₀, hχ₀X, hχ₀u⟩ := hex
    have hχ₀s : χ₀ ^ s = 1 := (hmemX χ₀).mp hχ₀X
    set F := (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1)
    have hshift : ∑ χ ∈ F, χ (u : ZMod ℓ) = ∑ χ ∈ F, (χ₀ * χ) (u : ZMod ℓ) := by
      refine (Finset.sum_nbij' (fun χ => χ₀ * χ) (fun χ => χ₀⁻¹ * χ) ?_ ?_ ?_ ?_ ?_).symm
      · intro χ hχ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        rw [mul_pow, hχ₀s, hχ, one_mul]
      · intro χ hχ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
        rw [mul_pow, inv_pow, hχ₀s, hχ, inv_one, one_mul]
      · intro χ _
        simp
      · intro χ _
        simp
      · intro χ _
        rfl
    have hmul : ∑ χ ∈ F, (χ₀ * χ) (u : ZMod ℓ) = χ₀ (u : ZMod ℓ) * ∑ χ ∈ F, χ (u : ZMod ℓ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [MulChar.mul_apply]
    rw [hmul] at hshift
    have h0 : (1 - χ₀ (u : ZMod ℓ)) * ∑ χ ∈ F, χ (u : ZMod ℓ) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hχ₀u
    · rw [h]
      simp

/-- For `χ^s = 1` with `s ≥ 2`: `conj (χ b) = χ (b^(s-1))`. -/
private lemma ls_conj (s : ℕ) (hs : 2 ≤ s) (χ : DirichletCharacter ℂ ℓ) (hχ : χ ^ s = 1) (b : ZMod ℓ) :
    (starRingEnd ℂ) (χ b) = χ (b ^ (s - 1)) := by
  by_cases hb : IsUnit b
  · set z := χ b with hz
    have hzs : z ^ s = 1 := by
      rw [hz, ← MulChar.pow_apply' χ (by omega), hχ, MulChar.one_apply hb]
    have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hzs (by omega)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    have hconj : (starRingEnd ℂ) z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
      simp
    have hpow : z ^ (s - 1) = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hzs]
    rw [hconj, map_pow, ← hz, hpow]
  · have h1 : χ b = 0 := MulChar.map_nonunit χ hb
    have h2 : ¬ IsUnit (b ^ (s - 1)) := by
      rwa [isUnit_pow_iff (by omega)]
    rw [h1, map_zero, MulChar.map_nonunit χ h2]

end LarsenShiftedCarmichael.P246nLS

open LarsenShiftedCarmichael.P246nLS in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_local_sum (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) (a b : ℕ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ≠ 1 ∧ χ ^ s = 1),
        χ (a : ZMod ℓ) * (starRingEnd ℂ) (χ (b : ZMod ℓ)) =
      (Nat.card {z : ZMod ℓ // z ^ s = (a : ZMod ℓ) * (b : ZMod ℓ) ^ (s - 1)} : ℂ) - 1 := by
  rw [Finset.sum_filter]
  have := Fact.mk hℓ
  rcases Nat.lt_or_ge s 2 with hs1 | hs2
  · -- s = 1: no character qualifies, and `z = a` has one solution
    have hs1' : s = 1 := by omega
    subst hs1'
    rw [Finset.sum_eq_zero (fun χ _ => by
      split_ifs with h
      · exact absurd (by rw [← pow_one χ]; exact h.2) h.1
      · rfl)]
    have : Nat.card {z : ZMod ℓ // z ^ 1 = (a : ZMod ℓ) * (b : ZMod ℓ) ^ (1 - 1)} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨(a : ZMod ℓ), by simp⟩, fun z => ?_⟩
      ext
      have := z.2
      simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at this
      exact this
    rw [this]
    simp
  · set c : ZMod ℓ := (a : ZMod ℓ) * (b : ZMod ℓ) ^ (s - 1) with hc
    calc _ = ∑ χ : DirichletCharacter ℂ ℓ, ((if χ ^ s = 1 then χ c else 0) - (if χ = 1 then χ c else 0)) := by
          apply Finset.sum_congr rfl
          intro χ _
          by_cases h1 : χ = 1
          · have h2 : χ ^ s = 1 := by rw [h1, one_pow]
            rw [if_neg (fun h => h.1 h1), if_pos h2, if_pos h1, sub_self]
          · by_cases h2 : χ ^ s = 1
            · rw [if_pos ⟨h1, h2⟩, if_pos h2, if_neg h1, sub_zero, ls_conj s hs2 χ h2, ← map_mul]
            · rw [if_neg (fun h => h2 h.2), if_neg h2, if_neg h1, sub_zero]
      _ = (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1), χ c) -
            (1 : DirichletCharacter ℂ ℓ) c := by
          rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ ℓ),
            if_pos (Finset.mem_univ _)]
      _ = _ := by
          by_cases hcu : IsUnit c
          · have := ls_sum_units s (by omega) hcu.unit
            rw [IsUnit.unit_spec] at this
            rw [this, MulChar.one_apply hcu]
          · have hzero : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1),
                χ c = 0 := fun χ _ => MulChar.map_nonunit χ hcu
            rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, MulChar.map_nonunit _ hcu]
            have hc0 : c = 0 := by
              by_contra h
              exact hcu (Ne.isUnit h)
            have : Nat.card {z : ZMod ℓ // z ^ s = c} = 1 := by
              rw [Nat.card_eq_one_iff_exists]
              refine ⟨⟨0, by rw [hc0, zero_pow (by omega)]⟩, fun z => ?_⟩
              ext
              have h : (z : ZMod ℓ) ^ s = 0 := by rw [← hc0]; exact z.2
              exact pow_eq_zero_iff (by omega) |>.mp h
            rw [this]
            simp
