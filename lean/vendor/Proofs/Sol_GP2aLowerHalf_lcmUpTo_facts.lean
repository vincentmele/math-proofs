/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.lcmUpTo_facts`, Prove2Me theorem 534ee954-8313-5a6e-8415-cc4cae398ced
  https://prove2.me/theorems/534ee954-8313-5a6e-8415-cc4cae398ced
Submission 33560de8-66f7-4976-83c1-87d9c59f7673 by vincentmele,
  submitted 2026-12-27 01:08 UTC, accepted 2026-12-27 01:11 UTC.
Statement by vincentmele, published 2026-12-26 21:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_lcmUpTo_facts`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

/-- Divisibility of the lcm of `1..N`, in terms of prime powers. -/
private theorem p244b_dvd_lcmUpto_iff (N n : ℕ) (hN : N ≠ 0) (hn : n ≠ 0) :
    n ∣ Nat.lcmUpto N ↔ ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ N := by
  rw [← Nat.factorization_le_iff_dvd hn (Nat.lcmUpto_ne_zero N)]
  constructor
  · intro h p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 := h p
    rw [Nat.factorization_lcmUpto N hpp] at h1
    have h2 : p ^ n.factorization p ≤ p ^ Nat.log p N := Nat.pow_le_pow_right hpp.pos h1
    exact h2.trans (Nat.pow_log_le_self p hN)
  · intro h p
    by_cases hp : p.Prime
    · rw [Nat.factorization_lcmUpto N hp]
      by_cases hpn : p ∈ n.primeFactors
      · exact Nat.le_log_of_pow_le hp.one_lt (h p hpn)
      · have : n.factorization p = 0 := by
          by_contra hne
          exact hpn (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [this]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `primePowerPart n ≤ y` iff every prime power exactly dividing `n` is `≤ y` (for `y ≥ 1`). -/
private theorem p244b_ppp_le_iff (y : ℝ) (hy : 1 ≤ y) (n : ℕ) :
    (primePowerPart n : ℝ) ≤ y ↔ ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ≤ y := by
  unfold primePowerPart
  constructor
  · intro h p hp
    have h1 : p ^ n.factorization p ≤ n.primeFactors.sup fun p => p ^ n.factorization p :=
      Finset.le_sup (f := fun p => p ^ n.factorization p) hp
    have h2 : p ^ n.factorization p ≤ max 1 (n.primeFactors.sup fun p => p ^ n.factorization p) :=
      h1.trans (le_max_right _ _)
    exact (Nat.cast_le.mpr h2).trans h
  · intro h
    have : max 1 (n.primeFactors.sup fun p => p ^ n.factorization p) ≤ ⌊y⌋₊ := by
      refine max_le ?_ ?_
      · exact Nat.le_floor (by simpa using hy)
      · refine Finset.sup_le fun p hp => ?_
        exact Nat.le_floor (h p hp)
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))

private theorem p244b_dvd_iff (y : ℝ) (hy : 1 ≤ y) (n : ℕ) (hn : 1 ≤ n) :
    n ∣ lcmUpTo y ↔ (primePowerPart n : ℝ) ≤ y := by
  have hN : ⌊y⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
    omega
  unfold lcmUpTo
  rw [p244b_dvd_lcmUpto_iff _ _ hN (by omega), p244b_ppp_le_iff y hy]
  refine forall₂_congr fun p _ => ?_
  rw [Nat.le_floor_iff (by positivity)]

/-- The finite set behind `PiStar`. -/
private noncomputable def p244bS (x y : ℝ) : Finset ℕ :=
  (Finset.Iic ⌊x⌋₊).filter fun p => p.Prime ∧ (p : ℝ) ≤ x ∧ (primePowerPart (p - 1) : ℝ) ≤ y

private theorem p244b_PiStar_eq (x y : ℝ) (hx : 0 ≤ x) : PiStar x y = (p244bS x y).card := by
  unfold PiStar p244bS
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Iic]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.le_floor h2, h1, h2, h3⟩
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

private theorem p244b_supply_card (y : ℝ) (hy : 1 ≤ y) (Y : ℝ) (hY : 1 < Y) :
    ((supply Y y).card : ℤ) = (PiStar Y y : ℤ) - (PiStar (Real.sqrt Y) y : ℤ) := by
  have hsY : Real.sqrt Y ≤ Y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [p244b_PiStar_eq Y y (by linarith), p244b_PiStar_eq _ y (Real.sqrt_nonneg _)]
  have key : supply Y y = (p244bS Y y).filter fun p : ℕ => Real.sqrt Y < (p : ℝ) := by
    unfold supply p244bS
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨h0, hp, h1, h2, h3⟩
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      refine ⟨⟨h0, hp, h2, ?_⟩, h1⟩
      exact (p244b_dvd_iff y hy (p - 1) hp1).mp h3
    · rintro ⟨⟨h0, hp, h2, h3⟩, h1⟩
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      exact ⟨h0, hp, h1, h2, (p244b_dvd_iff y hy (p - 1) hp1).mpr h3⟩
  have key2 : p244bS (Real.sqrt Y) y = (p244bS Y y).filter fun p : ℕ => ¬ (Real.sqrt Y < (p : ℝ)) := by
    unfold p244bS
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, not_lt]
    constructor
    · rintro ⟨h0, hp, h1, h3⟩
      have hY' : ⌊Real.sqrt Y⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_le_floor hsY
      exact ⟨⟨h0.trans hY', hp, h1.trans hsY, h3⟩, h1⟩
    · rintro ⟨⟨_, hp, _, h3⟩, h1⟩
      exact ⟨Nat.le_floor h1, hp, h1, h3⟩
  rw [key, key2]
  have := Finset.card_filter_add_card_filter_not (s := p244bS Y y) (fun p : ℕ => Real.sqrt Y < p)
  omega

private theorem p244b_log_lcm (y : ℝ) (hy : 2 ≤ y) :
    Real.log (lcmUpTo y : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y := by
  unfold lcmUpTo
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  refine (Chebyshev.psi_le_primeCounting_mul_log ⌊y⌋₊).trans ?_
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h2 : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have h3 : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by exact_mod_cast h1
  have := Real.log_le_log h3 h2
  gcongr

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_lcmUpTo_facts :
    (∀ y : ℝ, 1 ≤ y → ∀ n : ℕ, 1 ≤ n → (n ∣ lcmUpTo y ↔ (primePowerPart n : ℝ) ≤ y)) ∧
    (∀ y : ℝ, 1 ≤ y → ∀ Y : ℝ, 1 < Y →
      ((supply Y y).card : ℤ) = (PiStar Y y : ℤ) - (PiStar (Real.sqrt Y) y : ℤ)) ∧
    (∀ Cπ : ℝ, 1 ≤ Cπ →
      (∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t) →
      ∀ y : ℝ, 2 ≤ y →
        Real.log (lcmUpTo y : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y ∧
          (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y ≤ Cπ * y) := by
  refine ⟨fun y hy n hn => p244b_dvd_iff y hy n hn, fun y hy Y hY => p244b_supply_card y hy Y hY, ?_⟩
  intro Cπ _ hπ y hy
  refine ⟨p244b_log_lcm y hy, ?_⟩
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have := hπ y hy
  rw [le_div_iff₀ hl] at this
  exact this
