/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_qrand`, Prove2Me theorem fc5caa7c-508b-544e-9511-ff7288adee9e
  https://prove2.me/theorems/fc5caa7c-508b-544e-9511-ff7288adee9e
Submission 25fc8650-2f01-4cea-85c4-478175e0b49a by vincentmele,
  submitted 2026-12-30 01:20 UTC, accepted 2026-12-30 01:24 UTC.
Statement by vincentmele, published 2026-12-30 00:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qrand`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_qnum
import Theorems.Thm_LarsenShiftedCarmichael_p246r_dm
import Theorems.Thm_LarsenShiftedCarmichael_p246r_atysum
import Theorems.Thm_LarsenShiftedCarmichael_p246r_famb
import Theorems.Thm_LarsenShiftedCarmichael_p246r_qfinish

/-!
# Steps 1–2 of Proposition 7.6: the random set `𝒬 = 𝒬⁽³⁾` and its far sets

For one large `y` (the numerical conditions are hypotheses): primes are kept with probability `y^θ/p`, moduli with
probability `π₃` (`p246r_qnum`); the overlap sums (`p246r_dm`), the atypical sum (`p246r_atysum`) and the far
families (`p246r_famb`) give the hypotheses of `p246r_qfinish`, whose outcome is `𝒬`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

set_option maxHeartbeats 800000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qrand (ι ρ C y : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hy1 : 1 ≤ y) (hL : 2 ≤ Real.log y)
    (H2 : y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (H3 : 64 * (1 + Real.log y) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (H4 : 7 * (⌈2 * Real.log y⌉₊ : ℝ) + (7 * (⌈2 * Real.log y⌉₊ : ℝ)) ^ 6 * (1 + Real.log y) * y ^ ρ *
      Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ≤ Real.exp (-1) * y ^ ρ)
    (H5 : (y + 1) * Real.exp (-(⌈2 * Real.log y⌉₊ : ℝ)) ≤ 1 / 6)
    (H6 : 16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
      (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) ≤ C ^ 2 / 2880)
    (H7 : 16 * (y ^ ρ) ^ 2 ≤ C * y / Real.log y ^ 3)
    (H8 : (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) *
      Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) ≤ 1 / 6)
    (H10 : 7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 ≤ Real.log y ^ 3)
    (H11 : Real.log y ^ 7 * y ^ ρ ≤ 5 * y ^ 2)
    (H12 : ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)),
      (1 : ℝ) / p ≤ 5 / 2)
    (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓ6 : ℓ ≤ 6) (Q₀ : Finset ℕ)
    (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ)) :
    ∃ Q ⊆ Q₀,
      y ^ (1 / 6 - 2 * ι + ρ) / (40 * Real.log y ^ κ) < (Q.card : ℝ) ∧
      (Q.card : ℝ) < y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + 1 ∧
      ((Q.biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p, (Q.filter fun q => p ∈ ((q - 1) / 2).primeFactors).card ≤ ⌊y ^ ρ⌋₊) ∧
      ∀ T ⊆ Q, T.Nonempty → (T.card : ℝ) ≤ y ^ ρ →
        ∀ χ₁ : DirichletCharacter ℂ (∏ q ∈ T, q), χ₁.IsPrimitive → ∀ k : ℕ, k < ⌈y⌉₊ →
          ∃ (η : ℝ) (F : Finset ℕ), 2 / (⌈y⌉₊ : ℝ) ≤ η ∧ F ⊆ Q ∧
            (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
              k / (⌈y⌉₊ : ℝ))) ∧
            y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ (F.card : ℝ) ∧
            y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ η ^ 2 * (F.card : ℝ) := by
  classical
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log y := by linarith
  have hyθ1 : 1 ≤ y ^ (1 / 6 - 2 * ι) := Real.one_le_rpow hy1 (by linarith)
  have hyρ1 : 1 ≤ y ^ ρ := Real.one_le_rpow hy1 hρ.le
  have hθle : y ^ (1 / 6 - 2 * ι) ≤ y ^ ((1 : ℝ) / 6 - ι) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hyθρ : y ^ (1 / 6 - 2 * ι + ρ) = y ^ (1 / 6 - 2 * ι) * y ^ ρ := Real.rpow_add hy0 _ ρ
  have hQodd : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q := by
    intro q hq
    obtain ⟨hqp, -, -, hodd, -⟩ := hQ₀ q hq
    have h2 : q ≠ 2 := by rintro rfl; simp at hodd
    refine ⟨hqp.odd_of_ne_two h2, ?_⟩
    obtain ⟨j, hj⟩ := hodd
    omega
  have hharm : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ := fun q hq =>
    ⟨(hQodd q hq).1, (hQodd q hq).2, (hQ₀ q hq).2.2.1, (hQ₀ q hq).2.2.2.2.1, (hQ₀ q hq).2.2.2.2.2.1⟩
  have hbigθ : ∀ q ∈ Q₀, ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) ≤ (p : ℝ) :=
    fun q hq p hp => le_trans hθle ((hQ₀ q hq).2.2.2.2.2.2 p hp)
  have hπU : ∀ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors),
      0 ≤ y ^ (1 / 6 - 2 * ι) / (p : ℝ) ∧ y ^ (1 / 6 - 2 * ι) / (p : ℝ) ≤ 1 := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by linarith) (hbigθ q hq p hpq)
    exact ⟨div_nonneg (by linarith) hp0.le, (div_le_one hp0).2 (hbigθ q hq p hpq)⟩
  have hpley : ∀ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), (p : ℝ) ≤ y := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
    have hm0 : (q - 1) / 2 ≠ 0 := by have := (hQodd q hq).2; omega
    have hpm : p ≤ (q - 1) / 2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactors hpq)
    have : p ≤ q := hpm.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    exact le_trans (by exact_mod_cast this) (hQ₀ q hq).2.2.1
  -- the thinning probability
  obtain ⟨π₃, hπ₃0, hπ₃1, hT₀eq, hkeyℓ1, hP3, hμ⟩ := p246r_qnum ι ρ C y κ hι hι' hρ hρ' hC hy1 hL H2 ℓ hℓ2 hℓ6
    Q₀ hQ₀ hcard
  -- sizes
  have hNy : (Q₀.card : ℝ) ≤ y := by
    have hsub : Q₀ ⊆ Finset.Icc 1 ⌊y⌋₊ := fun q hq => Finset.mem_Icc.2
      ⟨(hQ₀ q hq).1.one_lt.le, Nat.le_floor (hQ₀ q hq).2.2.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (Q₀.card : ℝ) ≤ ((⌊y⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  have hmy : ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ≤ y ^ ρ := Nat.floor_le (by linarith)
  have hyρN : 16 * (y ^ ρ) ^ 2 ≤ (Q₀.card : ℝ) := le_trans H7 hcard
  -- the overlap sums
  have hk1 : 1 ≤ ⌈2 * Real.log y⌉₊ := by
    have : (1 : ℝ) ≤ 2 * Real.log y := by linarith
    exact Nat.one_le_iff_ne_zero.2 (by intro h; have := Nat.ceil_eq_zero.1 h; linarith)
  obtain ⟨hdmD, hdmM⟩ := p246r_dm y (y ^ (1 / 6 - 2 * ι)) hy1 hyθ1 ℓ ⌈2 * Real.log y⌉₊ hℓ6 hk1 Q₀ hharm hbigθ
  have hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧
      ¬ Disjoint ((q - 1) / 2).primeFactors ((q' - 1) / 2).primeFactors),
      π₃ * ∏ a ∈ ((q' - 1) / 2).primeFactors \ ((q - 1) / 2).primeFactors, (y ^ (1 / 6 - 2 * ι) / a) ≤
      π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y))) := by
    intro q hq
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hdmD q hq) hπ₃0
  have hDle : π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y))) ≤ y ^ ρ := by
    have h64 : (2 : ℝ) ^ ℓ ≤ 64 := by
      calc (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ6
        _ = 64 := by norm_num
    have h3 : 64 * (1 + Real.log y) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact H3
    calc π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))
        = 2 ^ ℓ * ((π₃ * (y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1)) * (1 + Real.log y)) := by ring
      _ ≤ 64 * (y ^ ρ * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) * (1 + Real.log y)) :=
          mul_le_mul h64 (mul_le_mul_of_nonneg_right hkeyℓ1 (by linarith)) (by positivity) (by norm_num)
      _ = y ^ ρ * (64 * (1 + Real.log y) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) := by ring
      _ ≤ y ^ ρ * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = y ^ ρ := mul_one _
  -- the atypical sum
  have h4m : 4 * ⌊y ^ ρ⌋₊ ≤ Q₀.card := by
    have : (4 * ⌊y ^ ρ⌋₊ : ℝ) ≤ Q₀.card := by
      have h1 : (y ^ ρ) ≤ (y ^ ρ) ^ 2 := by
        calc y ^ ρ = y ^ ρ * 1 := (mul_one _).symm
          _ ≤ y ^ ρ * y ^ ρ := mul_le_mul_of_nonneg_left hyρ1 (by linarith)
          _ = (y ^ ρ) ^ 2 := (sq _).symm
      push_cast; linarith
    exact_mod_cast this
  have hr0 : 0 ≤ 16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
      (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) / C ^ 2 := by positivity
  have hrN : 16 * ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ^ 2 * y ^ 2 * π₃ ≤ (16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
      (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) / C ^ 2) * (Q₀.card : ℝ) ^ 2 := by
    have hm2 : ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ^ 2 ≤ (y ^ ρ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmy 2
    have h3 := mul_le_mul hm2 hP3 hπ₃0 (by positivity)
    have h2 : C ^ 2 * y ^ 2 / Real.log y ^ 6 ≤ (Q₀.card : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hcard 2
      calc C ^ 2 * y ^ 2 / Real.log y ^ 6 = (C * y / Real.log y ^ 3) ^ 2 := by field_simp
        _ ≤ (Q₀.card : ℝ) ^ 2 := this
    calc 16 * ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ^ 2 * y ^ 2 * π₃ = (16 * y ^ 2) * (((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ^ 2 * π₃) := by ring
      _ ≤ (16 * y ^ 2) * ((y ^ ρ) ^ 2 *
            (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
            (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) / C ^ 2) *
            (C ^ 2 * y ^ 2 / Real.log y ^ 6) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hr0
  have hrle : 16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
      (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) / C ^ 2 ≤ 1 / 2880 := by
    rw [div_le_iff₀ (by positivity)]; linarith [H6]
  have hat := p246r_atysum y hy1 Q₀ (fun q hq => ⟨(hQ₀ q hq).1, (hQ₀ q hq).2.2.1⟩) ⌊y ^ ρ⌋₊ π₃ _ hπ₃0
    h4m hrN hr0 (by linarith)
  have hterm2 := le_trans hat (show 480 * (16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
      (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) / C ^ 2) ≤ 1 / 6 by linarith)
  -- the net and X₀
  have hNny : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hNn1 : ((⌈y⌉₊ : ℕ) : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hNnpos : 0 < ⌈y⌉₊ := by
    have : (0 : ℝ) < ⌈y⌉₊ := by linarith
    exact_mod_cast this
  have hX₀pos : 0 < y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) := by positivity
  have hT₀pos : 0 < y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) := by positivity
  have hX₀T : y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) * (384 * Real.pi ^ 2 * Real.log y ^ 4 * y ^ ρ *
      (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2) ≤ y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) := by
    have e : y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) * (384 * Real.pi ^ 2 * Real.log y ^ 4 * y ^ ρ *
        (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2) =
        y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) *
          (7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 / Real.log y ^ 3) := by
      rw [hyθρ, pow_add]; field_simp; ring
    rw [e]
    have : 7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 / Real.log y ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact H10
    calc _ ≤ y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) * 1 := mul_le_mul_of_nonneg_left this hT₀pos.le
      _ = _ := mul_one _
  have hNnX : 4 / ((⌈y⌉₊ : ℕ) : ℝ) ^ 2 * (y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ)) ≤
      y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) := by
    have h1 : 4 / ((⌈y⌉₊ : ℕ) : ℝ) ^ 2 ≤ 4 / y ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by linarith) hNny 2)
    have e : 4 / y ^ 2 * (y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ)) =
        y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) * (Real.log y ^ 7 * y ^ ρ / (5 * y ^ 2)) := by
      rw [hyθρ, pow_add]; field_simp; ring
    have h2 : Real.log y ^ 7 * y ^ ρ / (5 * y ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact H11
    calc _ ≤ 4 / y ^ 2 * (y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ)) :=
          mul_le_mul_of_nonneg_right h1 hT₀pos.le
      _ = _ := e
      _ ≤ y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) * 1 := mul_le_mul_of_nonneg_left h2 hX₀pos.le
      _ = _ := mul_one _
  have hT₀X : y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) ≤ y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) := by
    rw [hyθρ, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have h7 : (128 : ℝ) ≤ Real.log y ^ 7 := by
      calc (128 : ℝ) = 2 ^ 7 := by norm_num
        _ ≤ Real.log y ^ 7 := pow_le_pow_left₀ (by norm_num) hL 7
    have hLk : 0 ≤ Real.log y ^ κ := by positivity
    have : 20 * Real.log y ^ κ ≤ y ^ ρ * (Real.log y ^ κ * Real.log y ^ 7) := by
      calc 20 * Real.log y ^ κ ≤ 128 * Real.log y ^ κ := by linarith
        _ ≤ Real.log y ^ 7 * Real.log y ^ κ := mul_le_mul_of_nonneg_right h7 hLk
        _ = 1 * (Real.log y ^ κ * Real.log y ^ 7) := by ring
        _ ≤ y ^ ρ * (Real.log y ^ κ * Real.log y ^ 7) := mul_le_mul_of_nonneg_right hyρ1 (by positivity)
    calc y ^ (1 / 6 - 2 * ι) * (20 * Real.log y ^ κ) ≤
          y ^ (1 / 6 - 2 * ι) * (y ^ ρ * (Real.log y ^ κ * Real.log y ^ 7)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = y ^ (1 / 6 - 2 * ι) * y ^ ρ * (Real.log y ^ κ * Real.log y ^ 7) := by ring
  -- the far families
  have Hfar : ∀ T ⊆ Q₀, T.card ≤ ⌊y ^ ρ⌋₊ → T.Nonempty → ∀ χ : DirichletCharacter ℂ (∏ q ∈ T, q),
      χ.IsPrimitive →
      ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
        (Q₀.card.choose (2 * T.card) : ℝ) / 4 → ∀ j : ℕ, j < ⌈y⌉₊ →
      ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧
        y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) ≤
          π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ∧
        2 / ((⌈y⌉₊ : ℕ) : ℝ) ≤ η ∧
        y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) ≤
          η ^ 2 * (π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ)) ∧
        ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
          j / ((⌈y⌉₊ : ℕ) : ℝ)) := by
    intro T hTQ hTm hne χ _ htyp j _
    have hsy : (T.card : ℝ) ≤ y ^ ρ := le_trans (by exact_mod_cast hTm) hmy
    exact p246r_famb y ρ (Real.log y) _ _ ⌈y⌉₊ Q₀ T
      (fun F => π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ))
      (fun q hq => (hQ₀ q hq).1) hTQ hne hsy hyρN hL0 hNnpos hT₀pos (fun F hF => (hμ F hF).2.2)
      (fun F hF => ⟨(hμ F hF).1, (hμ F hF).2.1⟩) hX₀T hNnX χ htyp ((j : ℝ) / ((⌈y⌉₊ : ℕ) : ℝ))
  -- the hypotheses h1, h3 of p246r_qfinish
  have hUcard : ((Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors)).card : ℝ) ≤ y + 1 := by
    have hsub : Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors) ⊆ Finset.range (⌊y⌋₊ + 1) := fun p hp =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hpley p hp)))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    calc ((Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors)).card : ℝ) ≤ (⌊y⌋₊ + 1 : ℕ) := by
          exact_mod_cast this
      _ ≤ y + 1 := by push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ y)]
  have hratio : (((((⌈2 * Real.log y⌉₊ - 1) * (ℓ + 1) : ℕ) : ℝ) +
      π₃ * ((7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))) /
      (((⌊y ^ ρ⌋₊ : ℕ) : ℝ) + 1)) ≤ Real.exp (-1) := by
    have hm1 : y ^ ρ ≤ ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hk7 : ((((⌈2 * Real.log y⌉₊ - 1) * (ℓ + 1) : ℕ) : ℝ)) ≤ 7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ) := by
      have : (⌈2 * Real.log y⌉₊ - 1) * (ℓ + 1) ≤ 7 * ⌈2 * Real.log y⌉₊ := by
        have h7 : (⌈2 * Real.log y⌉₊ - 1) * (ℓ + 1) ≤ (⌈2 * Real.log y⌉₊ - 1) * 7 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact_mod_cast this
    have hπM : π₃ * ((7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 *
        ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y))) ≤
        (7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * (1 + Real.log y) * y ^ ρ * Real.log y ^ 3 /
          (40 * C * Real.log y ^ κ) := by
      calc π₃ * ((7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))
          = (7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * (π₃ * (y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1)) *
              (1 + Real.log y) := by ring
        _ ≤ (7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * (y ^ ρ * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) *
              (1 + Real.log y) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_left hkeyℓ1 (by positivity)
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ) + (7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * (1 + Real.log y) *
          y ^ ρ * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) := add_le_add hk7 hπM
      _ ≤ Real.exp (-1) * y ^ ρ := H4
      _ ≤ Real.exp (-1) * (((⌊y ^ ρ⌋₊ : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left hm1 (Real.exp_pos _).le
  have h1 : ((Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors)).card : ℝ) *
      (((((⌈2 * Real.log y⌉₊ - 1) * (ℓ + 1) : ℕ) : ℝ) +
        π₃ * ((7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))) /
        (((⌊y ^ ρ⌋₊ : ℕ) : ℝ) + 1)) ^ ⌈2 * Real.log y⌉₊ ≤ 1 / 6 := by
    have hr0' : 0 ≤ (((((⌈2 * Real.log y⌉₊ - 1) * (ℓ + 1) : ℕ) : ℝ) +
        π₃ * ((7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))) /
        (((⌊y ^ ρ⌋₊ : ℕ) : ℝ) + 1)) := by positivity
    have hpow := pow_le_pow_left₀ hr0' hratio ⌈2 * Real.log y⌉₊
    rw [← Real.exp_nat_mul, mul_neg_one] at hpow
    calc _ ≤ (y + 1) * Real.exp (-((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) :=
          mul_le_mul hUcard hpow (by positivity) (by linarith)
      _ ≤ 1 / 6 := H5
  have h3 : ((Q₀.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * ((⌈y⌉₊ : ℕ) : ℝ) *
      Real.exp (-(y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7)) /
        (8 * (1 + π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))))) ≤ 1 / 6 := by
    have he : Real.exp (-(y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7)) /
        (8 * (1 + π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))))) ≤
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : 8 * (1 + π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))) ≤ 16 * y ^ ρ := by
        linarith
      calc Real.log y ^ (κ + 7) * (8 * (1 + π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))))
          ≤ Real.log y ^ (κ + 7) * (16 * y ^ ρ) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 16 * y ^ ρ * Real.log y ^ (κ + 7) := by ring
    have hc1 : ((Q₀.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ ≤ (y + 1) ^ ⌊y ^ ρ⌋₊ :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc _ ≤ (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) *
            Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) := by
          apply mul_le_mul _ he (Real.exp_pos _).le (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) hNn1 (by positivity) (by positivity)
      _ ≤ 1 / 6 := H8
  obtain ⟨Q, hQsub, oP, oQ, oQlow, oP6, oF⟩ := p246r_qfinish y hy1 Q₀
    (fun q hq => ⟨(hQ₀ q hq).1, (hQ₀ q hq).2.2.1⟩) (fun q => ((q - 1) / 2).primeFactors)
    (fun p => y ^ (1 / 6 - 2 * ι) / (p : ℝ)) π₃ ℓ ⌈2 * Real.log y⌉₊ ⌊y ^ ρ⌋₊ ⌈y⌉₊ hNnpos hπU ⟨hπ₃0, hπ₃1⟩
    (fun q hq => le_of_eq (hQ₀ q hq).2.2.2.2.2.1)
    (π₃ * (2 ^ ℓ * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y))))
    ((7 * ((⌈2 * Real.log y⌉₊ : ℕ) : ℝ)) ^ 6 * ((y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) * (1 + Real.log y)))
    (y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7)) (by positivity) (by positivity) hD hdmM h1 hterm2 h3
    (by rw [hT₀eq]; exact hT₀X) Hfar
  refine ⟨Q, hQsub, ?_, ?_, ?_, oP6, ?_⟩
  · calc y ^ (1 / 6 - 2 * ι + ρ) / (40 * Real.log y ^ κ) =
          π₃ * (∑ q ∈ Q₀, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ)) / 2 := by
          rw [hT₀eq]; ring
      _ < _ := oQlow
  · calc (Q.card : ℝ) < 10 * (π₃ * ∑ q ∈ Q₀, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ)) + 1 :=
          oQ
      _ = y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + 1 := by rw [hT₀eq]; ring
  · have hy1' : 1 < y := by
      by_contra h
      push Not at h
      have := Real.log_nonpos hy0.le h
      linarith
    have hsub : Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors) ⊆
        (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)) := by
      intro p hp
      obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hpley p hp))),
        Nat.prime_of_mem_primeFactors hpq, ?_⟩
      calc y ^ ((1 : ℝ) / 7) < y ^ ((1 : ℝ) / 6 - ι) := Real.rpow_lt_rpow_of_exponent_lt hy1' (by linarith)
        _ ≤ (p : ℝ) := (hQ₀ q hq).2.2.2.2.2.2 p hpq
    have hsum : ∑ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), y ^ (1 / 6 - 2 * ι) / (p : ℝ) ≤
        y ^ (1 / 6 - 2 * ι) * (5 / 2) := by
      calc ∑ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), y ^ (1 / 6 - 2 * ι) / (p : ℝ)
          = y ^ (1 / 6 - 2 * ι) * ∑ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), (1 : ℝ) / p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring
        _ ≤ y ^ (1 / 6 - 2 * ι) * ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter
              (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)), (1 : ℝ) / p := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
        _ ≤ y ^ (1 / 6 - 2 * ι) * (5 / 2) := mul_le_mul_of_nonneg_left H12 (by linarith)
    linarith
  · intro T hTQ hne hTρ χ hχ j hj
    have hTm : T.card ≤ ⌊y ^ ρ⌋₊ := Nat.le_floor hTρ
    obtain ⟨η, F, h1, h2, h3, h4, h5⟩ := oF T hTQ hne hTm χ hχ j hj
    have hX₂ : y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 7) / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) (by linarith)
    exact ⟨η, F, h1, h2, h3, le_trans hX₂ h4.le, le_trans hX₂ h5.le⟩
