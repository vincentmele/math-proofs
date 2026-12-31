/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_classes`, Prove2Me theorem 8261a969-f5f4-506f-852a-5ece0b7b4d4a
  https://prove2.me/theorems/8261a969-f5f4-506f-852a-5ece0b7b4d4a
Submission 98c981fb-9df6-40fe-b2d2-553bd254f941 by vincentmele,
  submitted 2026-12-30 02:27 UTC, accepted 2026-12-30 02:29 UTC.
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_classes`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The forbidden classes of the forms `n`, `2dn + a`, `2d'n + a` at a prime `p`

The classes are `0` and, for `p ∤ 2d` (resp. `2d'`), the one class `−a(2d)⁻¹` (resp. `−a(2d')⁻¹`); they are distinct
unless `p ∣ d − d'`. So there are at most three, and with `ν_p` one less than their number,
`1 − ν_p/p ≤ (1 − 1/p)² w_p`, where `w_2 = 4`, `w_p = 1 + 6/p` for odd `p ∣ dd'`, `w_p = 1 + 1/(p − 2)` for odd
`p ∣ d − d'` with `p ∤ dd'`, and `w_p = 1` otherwise.
-/

namespace P246uClasses

open Finset

/-- The forbidden classes at `p`. -/
private def Om (d d' : ℕ) (a : ℤ) (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨ (p : ℤ) ∣ 2 * d' * r + a)

private def nu (d d' : ℕ) (a : ℤ) (p : ℕ) : ℕ := (Om d d' a p).card - 1

private lemma not_dvd_a {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a = 1 ∨ a = -1) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases ha with rfl | rfl
    · exact h
    · exact dvd_neg.1 h
  have := Int.eq_one_of_dvd_one (by positivity) h1
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- At most one class `r < p` with `p ∣ 2dr + a`. -/
private lemma one_class (d : ℕ) {a : ℤ} (ha : a = 1 ∨ a = -1) {p : ℕ} (hp : p.Prime) :
    ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ 2 * d * r + a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro r hr r' hr'
  rw [Finset.mem_filter, Finset.mem_range] at hr hr'
  have hdiff : (p : ℤ) ∣ 2 * d * ((r : ℤ) - r') := by
    have := dvd_sub hr.2 hr'.2; rw [show 2 * (d : ℤ) * r + a - (2 * d * r' + a) =
      2 * d * ((r : ℤ) - r') by ring] at this; exact this
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpz.dvd_or_dvd hdiff with h1 | h1
  · -- `p ∣ 2d`: then `p ∣ a`
    exfalso
    have : (p : ℤ) ∣ 2 * d * r := dvd_mul_of_dvd_left h1 _
    have : (p : ℤ) ∣ a := (dvd_add_right this).1 hr.2
    exact not_dvd_a hp ha this
  · have h2 : ((r : ℤ) - r').natAbs < p := by omega
    have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simpa using h2)
    omega

private lemma card_Om_le (d d' : ℕ) {a : ℤ} (ha : a = 1 ∨ a = -1) {p : ℕ} (hp : p.Prime) :
    (Om d d' a p).card ≤ 3 := by
  have hsub : Om d d' a p ⊆ {0} ∪ (Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ 2 * d * r + a) ∪
      (Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ 2 * d' * r + a) := by
    intro r hr
    rw [Om, Finset.mem_filter] at hr
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    rcases hr.2 with h | h | h
    · left; left; exact h
    · left; right; exact ⟨hr.1, h⟩
    · right; exact ⟨hr.1, h⟩
  have h1 := Finset.card_union_le ({0} ∪ (Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ 2 * d * r + a))
    ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ 2 * d' * r + a))
  have h2 := Finset.card_union_le ({0} : Finset ℕ) ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ 2 * d * r + a))
  have h3 := one_class d ha hp
  have h4 := one_class d' ha hp
  rw [Finset.card_singleton] at h2
  have h5 := Finset.card_le_card hsub
  omega

private lemma zero_mem (d d' : ℕ) (a : ℤ) {p : ℕ} (hp : 0 < p) : 0 ∈ Om d d' a p := by
  rw [Om, Finset.mem_filter, Finset.mem_range]; exact ⟨hp, Or.inl rfl⟩

/-- A class `r ≠ 0` with `p ∣ 2dr + a`, for odd `p ∤ d`. -/
private lemma exists_class (d : ℕ) {a : ℤ} (ha : a = 1 ∨ a = -1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ p ∣ d) : ∃ r, r < p ∧ r ≠ 0 ∧ (p : ℤ) ∣ 2 * d * r + a := by
  haveI := Fact.mk hp
  have h2d : ((2 * d : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    · exact hpd h
  set r := ((-(a : ZMod p)) * ((2 * d : ℕ) : ZMod p)⁻¹).val with hr
  have hrcast : (r : ZMod p) = (-(a : ZMod p)) * ((2 * d : ℕ) : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have hdvd : (p : ℤ) ∣ 2 * d * r + a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h2d' : (2 * (d : ZMod p)) ≠ 0 := by push_cast at h2d; exact h2d
    have : (2 * (d : ZMod p)) * (r : ZMod p) = -(a : ZMod p) := by
      rw [hrcast]; push_cast
      rw [mul_comm (-(a : ZMod p)), ← mul_assoc, mul_inv_cancel₀ h2d', one_mul]
    linear_combination this
  refine ⟨r, ZMod.val_lt _, ?_, hdvd⟩
  intro h0
  rw [h0] at hdvd
  simp only [Nat.cast_zero, mul_zero, zero_add] at hdvd
  exact not_dvd_a hp ha hdvd

/-- The local factor. -/
private noncomputable def w (d d' : ℕ) (δ p : ℕ) : ℝ :=
  (if p = 2 then 4 else 1) * (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) *
    (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ δ then 1 + 1 / ((p : ℝ) - 2) else 1)

private lemma local_bound (d d' : ℕ) (hdd : d ≠ d') {a : ℤ} (ha : a = 1 ∨ a = -1) {p : ℕ} (hp : p.Prime) :
    1 - (nu d d' a p : ℝ) / p ≤ (1 - 1 / (p : ℝ)) ^ 2 * w d d' ((d : ℤ) - d').natAbs p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnu0 : (0 : ℝ) ≤ nu d d' a p := Nat.cast_nonneg _
  set δ := ((d : ℤ) - d').natAbs with hδ
  by_cases h2 : p = 2
  · subst h2
    simp only [w, if_true, ne_eq, not_true_eq_false, false_and, if_false, mul_one]
    have : (0 : ℝ) ≤ (nu d d' a 2 : ℝ) / 2 := by positivity
    norm_num; linarith
  by_cases hdd' : p ∣ d * d'
  · have e : w d d' δ p = 1 + 6 / (p : ℝ) := by simp [w, h2, hdd']
    rw [e]
    have h3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ (nu d d' a p : ℝ) / p := by positivity
    have key : 1 ≤ (1 - 1 / (p : ℝ)) ^ 2 * (1 + 6 / p) := by
      rw [show (1 - 1 / (p : ℝ)) ^ 2 * (1 + 6 / p) = (p - 1) ^ 2 * (p + 6) / p ^ 3 by field_simp]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpd : ¬ p ∣ d := fun h => hdd' (dvd_mul_of_dvd_left h _)
  have hpd' : ¬ p ∣ d' := fun h => hdd' (dvd_mul_of_dvd_right h _)
  obtain ⟨r₁, hr₁p, hr₁0, hr₁⟩ := exists_class d ha hp h2 hpd
  obtain ⟨r₂, hr₂p, hr₂0, hr₂⟩ := exists_class d' ha hp h2 hpd'
  have hmem1 : r₁ ∈ Om d d' a p := by
    rw [Om, Finset.mem_filter, Finset.mem_range]; exact ⟨hr₁p, Or.inr (Or.inl hr₁)⟩
  have hmem2 : r₂ ∈ Om d d' a p := by
    rw [Om, Finset.mem_filter, Finset.mem_range]; exact ⟨hr₂p, Or.inr (Or.inr hr₂)⟩
  have h0 := zero_mem d d' a hp.pos
  by_cases hδp : p ∣ δ
  · -- `ν ≥ 1`
    have e : w d d' δ p = 1 + 1 / ((p : ℝ) - 2) := by simp [w, h2, hdd', hδp]
    rw [e]
    have hc : 2 ≤ (Om d d' a p).card := by
      have : ({0, r₁} : Finset ℕ) ⊆ Om d d' a p := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact h0
        · exact hmem1
      have := Finset.card_le_card this
      rwa [Finset.card_pair (Ne.symm hr₁0)] at this
    have hnu : (1 : ℝ) ≤ nu d d' a p := by
      have : 1 ≤ nu d d' a p := by unfold nu; omega
      exact_mod_cast this
    have h3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hp0' : (p : ℝ) ≠ 0 := hp0.ne'
    have key : 1 - 1 / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 2 * (1 + 1 / ((p : ℝ) - 2)) := by
      rw [show (1 - 1 / (p : ℝ)) ^ 2 * (1 + 1 / ((p : ℝ) - 2)) = (p - 1) ^ 3 / (p ^ 2 * (p - 2)) by
        field_simp; ring]
      rw [show 1 - 1 / (p : ℝ) = (p - 1) / p by field_simp]
      rw [div_le_div_iff₀ hp0 (by have : 0 < (p : ℝ) - 2 := by linarith
                                  positivity)]
      nlinarith
    have : (1 : ℝ) / p ≤ (nu d d' a p : ℝ) / p := div_le_div_of_nonneg_right hnu hp0.le
    linarith
  · -- `ν ≥ 2`
    have e : w d d' δ p = 1 := by simp [w, h2, hdd', hδp]
    rw [e, mul_one]
    have hr12 : r₁ ≠ r₂ := by
      intro h; subst h
      have hd : (p : ℤ) ∣ 2 * (((d : ℤ) - d') * r₁) := by
        have := dvd_sub hr₁ hr₂
        rw [show 2 * (d : ℤ) * r₁ + a - (2 * d' * r₁ + a) = 2 * (((d : ℤ) - d') * r₁) by ring] at this
        exact this
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      rcases hpz.dvd_or_dvd hd with h | h
      · have : (p : ℤ) ∣ 2 := h
        have : p ∣ 2 := by exact_mod_cast this
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      · rcases hpz.dvd_or_dvd h with h | h
        · apply hδp
          have : (p : ℤ) ∣ (δ : ℤ) := by rw [hδ, Int.natCast_natAbs, dvd_abs]; exact h
          exact_mod_cast this
        · have : p ∣ r₁ := by exact_mod_cast h
          exact hr₁0 (Nat.eq_zero_of_dvd_of_lt this hr₁p)
    have hc : 3 ≤ (Om d d' a p).card := by
      have : ({0, r₁, r₂} : Finset ℕ) ⊆ Om d d' a p := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact h0
        · exact hmem1
        · exact hmem2
      have h3 := Finset.card_le_card this
      have : ({0, r₁, r₂} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; exact ⟨Ne.symm hr₁0, Ne.symm hr₂0⟩),
          Finset.card_pair hr12]
      omega
    have hnu : (2 : ℝ) ≤ nu d d' a p := by
      have : 2 ≤ nu d d' a p := by unfold nu; omega
      exact_mod_cast this
    have : (2 : ℝ) / p ≤ (nu d d' a p : ℝ) / p := div_le_div_of_nonneg_right hnu hp0.le
    have key : 1 - 2 / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 2 := by
      have : (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / p + 1 / p ^ 2 := by field_simp; ring
      rw [this]; have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
      linarith
    linarith

end P246uClasses

open P246uClasses in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_classes (d d' : ℕ) (hdd : d ≠ d') (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) :
    ((Finset.range p).filter (fun r : ℕ => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨ (p : ℤ) ∣ 2 * d' * r + a)).card ≤ 3 ∧
    1 - ((((Finset.range p).filter (fun r : ℕ => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨
        (p : ℤ) ∣ 2 * d' * r + a)).card - 1 : ℕ) : ℝ) / p ≤
      (1 - 1 / (p : ℝ)) ^ 2 *
        ((if p = 2 then 4 else 1) * (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) *
          (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ ((d : ℤ) - d').natAbs then 1 + 1 / ((p : ℝ) - 2) else 1)) :=
  ⟨card_Om_le d d' ha hp, local_bound d d' hdd ha hp⟩
