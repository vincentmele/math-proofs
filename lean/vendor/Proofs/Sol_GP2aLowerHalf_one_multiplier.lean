/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.one_multiplier`, Prove2Me theorem 0b99cb2e-0d5a-5987-bc2c-8ec47d3e8e25
  https://prove2.me/theorems/0b99cb2e-0d5a-5987-bc2c-8ec47d3e8e25
Submission bb72d7de-8690-4236-be8c-6d693e6e12d8 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:09 UTC.
Statement by vincentmele, published 2026-12-27 02:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_one_multiplier`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace GP2aLowerHalf

private theorem p244e_om_main (Y T₀ : ℝ) (hY : 2 ≤ Y) (hT₀ : 1 ≤ T₀) (hT₀Y : T₀ < Y) (Ds : Finset ℕ)
    (hDs : ∀ d ∈ Ds, T₀ ≤ d) (Rd : ℕ → Finset ℕ)
    (hRd : ∀ d ∈ Ds, ∀ p ∈ Rd d, p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]) :
    ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y / T₀ ∧
      T₀ / Y * ∑ d ∈ Ds, ((Rd d).card : ℝ) ≤ ((Ds.filter fun d => d * h + 1 ∈ Rd d).card : ℝ) := by
  have hT0pos : 0 < T₀ := by linarith
  have hYpos : 0 < Y := by linarith
  have hYT : 1 ≤ Y / T₀ := by rw [le_div_iff₀ hT0pos]; linarith
  set t : Finset ℕ := Finset.Icc 1 ⌊Y / T₀⌋₊ with ht
  have htne : t.Nonempty := ⟨1, by
    rw [ht, Finset.mem_Icc]; exact ⟨le_rfl, Nat.le_floor (by simpa using hYT)⟩⟩
  have htcard : (t.card : ℝ) ≤ Y / T₀ := by
    rw [ht]; simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  set s : Finset (Σ _ : ℕ, ℕ) := Ds.sigma Rd with hs
  set f : (Σ _ : ℕ, ℕ) → ℕ := fun x => (x.2 - 1) / x.1 with hf
  -- facts about a pair
  have hpair : ∀ x ∈ s, x.1 ∈ Ds ∧ x.2 ∈ Rd x.1 ∧ x.1 ∣ x.2 - 1 ∧ 1 ≤ x.1 ∧ 2 ≤ x.2 ∧
      (x.1 : ℝ) ≥ T₀ ∧ (x.2 : ℝ) ≤ Y := by
    intro x hx
    rw [hs, Finset.mem_sigma] at hx
    obtain ⟨hd, hp⟩ := hx
    obtain ⟨hpr, hpY, hpm⟩ := hRd _ hd _ hp
    have hdT := hDs _ hd
    have h1d : 1 ≤ x.1 := by
      have : (1 : ℝ) ≤ x.1 := le_trans hT₀ hdT
      exact_mod_cast this
    have hp2 := hpr.two_le
    refine ⟨hd, hp, ?_, h1d, hp2, hdT, hpY⟩
    exact (Nat.modEq_iff_dvd' (by omega)).1 hpm.symm
  have hmaps : ∀ x ∈ s, f x ∈ t := by
    intro x hx
    obtain ⟨hd, hp, hdv, h1d, hp2, hdT, hpY⟩ := hpair x hx
    rw [ht, Finset.mem_Icc]
    constructor
    · show 1 ≤ (x.2 - 1) / x.1
      apply (Nat.one_le_div_iff (by omega)).2
      exact Nat.le_of_dvd (by omega) hdv
    · apply Nat.le_floor
      have h1 : ((x.2 - 1) / x.1 : ℕ) * x.1 ≤ x.2 - 1 := Nat.div_mul_le_self _ _
      have h2 : ((((x.2 - 1) / x.1 : ℕ) : ℝ)) * (x.1 : ℝ) ≤ Y - 1 := by
        have : (((x.2 - 1) / x.1 * x.1 : ℕ) : ℝ) ≤ ((x.2 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this
        linarith
      rw [le_div_iff₀ hT0pos]
      show (((x.2 - 1) / x.1 : ℕ) : ℝ) * T₀ ≤ Y
      have hq0 : (0 : ℝ) ≤ (((x.2 - 1) / x.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hcard_s : (s.card : ℝ) = ∑ d ∈ Ds, ((Rd d).card : ℝ) := by
    rw [hs, Finset.card_sigma]; push_cast; rfl
  have hb : t.card • (T₀ / Y * ∑ d ∈ Ds, ((Rd d).card : ℝ)) ≤ (s.card : ℝ) := by
    rw [nsmul_eq_mul, hcard_s]
    have hS : 0 ≤ ∑ d ∈ Ds, ((Rd d).card : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have : (t.card : ℝ) * (T₀ / Y) ≤ 1 := by
      calc (t.card : ℝ) * (T₀ / Y) ≤ Y / T₀ * (T₀ / Y) := by gcongr
        _ = 1 := by field_simp
    calc (t.card : ℝ) * (T₀ / Y * ∑ d ∈ Ds, ((Rd d).card : ℝ))
        = ((t.card : ℝ) * (T₀ / Y)) * ∑ d ∈ Ds, ((Rd d).card : ℝ) := by ring
      _ ≤ 1 * ∑ d ∈ Ds, ((Rd d).card : ℝ) := mul_le_mul_of_nonneg_right this hS
      _ = _ := one_mul _
  obtain ⟨h, hht, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne hb
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [ht, Finset.mem_Icc] at hht; exact hht.1
  · rw [ht, Finset.mem_Icc] at hht
    exact (Nat.cast_le.2 hht.2).trans (Nat.floor_le (by positivity))
  · refine hfib.trans ?_
    have hle : (s.filter fun x => f x = h).card ≤ (Ds.filter fun d => d * h + 1 ∈ Rd d).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.1)
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
        obtain ⟨hxs, hxh⟩ := hx
        obtain ⟨hd, hp, hdv, h1d, hp2, hdT, hpY⟩ := hpair x hxs
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        refine ⟨hd, ?_⟩
        have : x.2 = x.1 * h + 1 := by
          have h3 : (x.2 - 1) / x.1 = h := hxh
          have h4 := Nat.mul_div_cancel' hdv
          rw [h3] at h4
          omega
        rw [← this]; exact hp
      · intro x hx x' hx' hxx
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hx'
        obtain ⟨hxs, hxh⟩ := hx
        obtain ⟨hx's, hx'h⟩ := hx'
        obtain ⟨hd, hp, hdv, h1d, hp2, hdT, hpY⟩ := hpair x hxs
        obtain ⟨hd', hp', hdv', h1d', hp2', hdT', hpY'⟩ := hpair x' hx's
        have e1 : x.2 = x.1 * h + 1 := by
          have h3 : (x.2 - 1) / x.1 = h := hxh
          have h4 := Nat.mul_div_cancel' hdv
          rw [h3] at h4; omega
        have e2 : x'.2 = x'.1 * h + 1 := by
          have h3 : (x'.2 - 1) / x'.1 = h := hx'h
          have h4 := Nat.mul_div_cancel' hdv'
          rw [h3] at h4; omega
        have hxx' : x.1 = x'.1 := hxx
        rcases x with ⟨a, b⟩
        rcases x' with ⟨a', b'⟩
        simp only at hxx' e1 e2
        subst hxx'
        have : b = b' := by omega
        subst this; rfl
    exact_mod_cast hle

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_one_multiplier (Y T₀ : ℝ) (hY : 2 ≤ Y) (hT₀ : 1 ≤ T₀) (hT₀Y : T₀ < Y) (Ds : Finset ℕ)
    (hDs : ∀ d ∈ Ds, T₀ ≤ d) (Rd : ℕ → Finset ℕ)
    (hRd : ∀ d ∈ Ds, ∀ p ∈ Rd d, p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]) :
    ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y / T₀ ∧
      T₀ / Y * ∑ d ∈ Ds, ((Rd d).card : ℝ) ≤ ((Ds.filter fun d => d * h + 1 ∈ Rd d).card : ℝ) :=
  p244e_om_main Y T₀ hY hT₀ hT₀Y Ds hDs Rd hRd
