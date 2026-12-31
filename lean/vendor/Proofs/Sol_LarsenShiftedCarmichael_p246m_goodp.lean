/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_goodp`, Prove2Me theorem 17ca91ed-cc78-5587-850c-fa9bccc61dfd
  https://prove2.me/theorems/17ca91ed-cc78-5587-850c-fa9bccc61dfd
Submission a7d627de-3832-454d-a32f-16ecf8092e06 by vincentmele,
  submitted 2026-12-29 17:58 UTC, accepted 2026-12-29 18:02 UTC.
Statement by vincentmele, published 2026-12-29 17:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_goodp`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246m_bvap
import Theorems.Thm_LarsenShiftedCarmichael_p246m_dyadic
import Theorems.Thm_LarsenShiftedCarmichael_p246m_mult

open LarsenShiftedCarmichael Filter Topology

namespace M32h

private lemma rpow_nat (y a : ℝ) (hy : 0 ≤ y) (n : ℕ) : (y ^ a) ^ n = y ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]

end M32h

open M32h in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_goodp (β : ℝ) (hβ : 0 < β) (hβ' : β < 3 / 5) :
    ∃ c₀ y₀ : ℝ, 0 < c₀ ∧ ∀ y : ℝ, y₀ ≤ y → ∃ G : Finset ℕ,
      c₀ * y ^ ((1 : ℝ) / 6) / Real.log y ≤ (G.card : ℝ) ∧
        ∀ p ∈ G, p.Prime ∧ y ^ ((1 : ℝ) / 6) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ^ ((1 : ℝ) / 6) ∧
          ∑ q ∈ (Finset.Icc 1 ⌊((y - 1) / (2 * (p : ℝ))) ^ β⌋₊).filter (fun q => 2 * p ∣ q),
              apError (((2 * p : ℕ) : ℝ) * ((y - 1) / (2 * (p : ℝ)))) q ≤
            ((y - 1) / (2 * (p : ℝ))) / Real.log ((y - 1) / (2 * (p : ℝ))) ^ 5 := by
  classical
  set κ : ℝ := (1 / 2 - 5 * β / 6) / 2 with hκ
  have hκpos : 0 < κ := by rw [hκ]; linarith
  obtain ⟨C₂, Y₀, hC₂⟩ := LarsenShiftedCarmichael.p246m_bvap 7 κ hκpos
  obtain ⟨c, z₀, hc, hcz⟩ := LarsenShiftedCarmichael.p246m_dyadic
  set C' := max C₂ 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hev : ∀ᶠ y : ℝ in atTop, max (Y₀ + 1) 4 ≤ y ∧ max z₀ 17 ≤ y ^ ((1 : ℝ) / 6) ∧
      2 ≤ y ^ κ ∧ 3072 * C' / c + 1 ≤ Real.log y :=
    (eventually_ge_atTop _).and (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop hκpos).eventually_ge_atTop _).and
        (Real.tendsto_log_atTop.eventually_ge_atTop _)))
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 hev
  refine ⟨c / 2, y₀, by positivity, fun y hy => ?_⟩
  obtain ⟨hy1, hz1, hyκ, hLbig⟩ := hy₀ y hy
  have hy4 : 4 ≤ y := (le_max_right _ _).trans hy1
  have hYY : Y₀ ≤ y - 1 := by have := (le_max_left _ _).trans hy1; linarith
  have hypos : 0 < y := by linarith
  have hz17 : 17 ≤ y ^ ((1 : ℝ) / 6) := (le_max_right _ _).trans hz1
  have hzz₀ : z₀ ≤ y ^ ((1 : ℝ) / 6) := (le_max_left _ _).trans hz1
  set z := y ^ ((1 : ℝ) / 6) with hz
  have hzpos : 0 < z := by linarith
  set L := Real.log y with hL
  have hLpos : 0 < L := by
    have : 0 ≤ 3072 * C' / c := div_nonneg (mul_nonneg (by norm_num) hC'0) hc.le
    linarith
  have hy6 : z ^ 6 = y := by
    rw [hz, rpow_nat y _ hypos.le 6]; norm_num
  have hz5 : z ^ 5 = y ^ ((5 : ℝ) / 6) := by
    rw [hz, rpow_nat y _ hypos.le 5]; norm_num
  have hz4 : z ^ 4 = y ^ ((2 : ℝ) / 3) := by
    rw [hz, rpow_nat y _ hypos.le 4]; norm_num
  have hyz : y / z = z ^ 5 := by
    rw [← hy6]; field_simp
  -- the exponents
  have h2κ : 2 * κ = 1 / 2 - 5 * β / 6 := by rw [hκ]; ring
  have hκ4 : κ < 1 / 4 := by rw [hκ]; linarith
  set Qs : ℝ := y ^ (5 * β / 6) with hQs
  have hQ1 : Qs ≤ (y - 1) ^ ((1 : ℝ) / 2 - κ) := by
    have ha : (0 : ℝ) ≤ 1 / 2 - κ := by linarith
    have h1 : Qs = y ^ ((1 : ℝ) / 2 - κ) / y ^ κ := by
      rw [← Real.rpow_sub hypos, hQs]; congr 1; linarith
    have h2 : y ^ ((1 : ℝ) / 2 - κ) / y ^ κ ≤ y ^ ((1 : ℝ) / 2 - κ) / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hyκ
    have h3 : (2 : ℝ) ^ ((1 : ℝ) / 2 - κ) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 2 - κ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h4 : y ^ ((1 : ℝ) / 2 - κ) / 2 ≤ (y / 2) ^ ((1 : ℝ) / 2 - κ) := by
      rw [Real.div_rpow hypos.le (by norm_num)]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    have h5 : (y / 2) ^ ((1 : ℝ) / 2 - κ) ≤ (y - 1) ^ ((1 : ℝ) / 2 - κ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) ha
    linarith
  have hQ2 : Qs < (z / 2) ^ 4 := by
    have h1 : Qs ≤ y ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : y ^ ((1 : ℝ) / 2) = z ^ 4 / z := by
      rw [hz4, hz, ← Real.rpow_sub hypos]; norm_num
    have h3 : z ^ 4 / z < (z / 2) ^ 4 := by
      rw [div_pow, div_lt_div_iff₀ hzpos (by norm_num)]
      have : 0 < z ^ 4 := by positivity
      nlinarith
    linarith
  -- the primes in [z/2, z]
  set G₀ : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter (fun p => p.Prime ∧ z / 2 ≤ (p : ℝ)) with hG₀
  have hG₀mem : ∀ p : ℕ, p ∈ G₀ ↔ p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z := by
    intro p
    rw [hG₀, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h4, (Nat.le_floor_iff hzpos.le).1 h2⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨h3.one_lt.le, Nat.le_floor h5⟩, h3, h4⟩
  have hG₀card : c * z / Real.log z ≤ (G₀.card : ℝ) := by
    have h := hcz z hzz₀
    have hset : {p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z} = ↑G₀ := by
      ext p; simp only [Set.mem_setOf_eq, Finset.mem_coe, hG₀mem]
    rw [hset, Set.ncard_coe_finset] at h
    exact h
  have hG : ∀ p ∈ G₀, p.Prime ∧ z / 2 ≤ (p : ℝ) := fun p hp => ⟨((hG₀mem p).1 hp).1, ((hG₀mem p).1 hp).2.1⟩
  -- notation for the cofactor bound
  obtain ⟨xp, hxp⟩ : ∃ xp : ℕ → ℝ, ∀ p : ℕ, xp p = (y - 1) / (2 * (p : ℝ)) := ⟨_, fun _ => rfl⟩
  simp only [← hxp]
  have hmul : ∀ p ∈ G₀, ((2 * p : ℕ) : ℝ) * xp p = y - 1 := by
    intro p hp
    have : (0 : ℝ) < p := by exact_mod_cast (hG p hp).1.pos
    rw [hxp]; push_cast; field_simp
  have hxp_up : ∀ p ∈ G₀, xp p ≤ z ^ 5 := by
    intro p hp
    have hp' := (hG₀mem p).1 hp
    have : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    rw [hxp, ← hyz]
    apply div_le_div₀ hypos.le (by linarith) hzpos (by linarith [hp'.2.1])
  have hxp_lo : ∀ p ∈ G₀, z ^ 5 / 4 ≤ xp p := by
    intro p hp
    have hp' := (hG₀mem p).1 hp
    have : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    have e : z ^ 5 / 4 = (y / 2) / (2 * z) := by rw [← hy6]; field_simp <;> norm_num
    rw [hxp, e]
    apply div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith [hp'.2.2])
  have hxpβ : ∀ p ∈ G₀, xp p ^ β ≤ Qs := by
    intro p hp
    have h0 : 0 ≤ xp p := by
      have := hxp_lo p hp
      have : 0 < z ^ 5 := by positivity
      linarith
    have h1 : xp p ^ β ≤ (z ^ 5) ^ β := Real.rpow_le_rpow h0 (hxp_up p hp) hβ.le
    have h2 : (z ^ 5) ^ β = Qs := by
      rw [hz5, ← Real.rpow_mul hypos.le, hQs]; congr 1; ring
    linarith
  set M := ⌊Qs⌋₊ with hM
  have hMlt : (M : ℝ) < (z / 2) ^ 4 := lt_of_le_of_lt (Nat.floor_le (by positivity)) hQ2
  have hnn : ∀ q, 0 ≤ apError (y - 1) q := fun q => by
    unfold apError; exact Real.iSup_nonneg (fun c => abs_nonneg _)
  -- the sum of the errors over p
  have hSp : ∀ p ∈ G₀, ∑ q ∈ (Finset.Icc 1 ⌊xp p ^ β⌋₊).filter (fun q => 2 * p ∣ q),
        apError (((2 * p : ℕ) : ℝ) * xp p) q ≤
      ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), apError (y - 1) q := by
    intro p hp
    rw [hmul p hp]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.floor_le_floor (hxpβ p hp))⟩, hq.2⟩
    · intro q _ _; exact hnn q
  have hsumG : ∑ p ∈ G₀, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), apError (y - 1) q ≤
      3 * (C₂ * (y - 1) / Real.log (y - 1) ^ 7) := by
    have h1 := LarsenShiftedCarmichael.p246m_mult z hzpos G₀ hG M hMlt (fun q => apError (y - 1) q) hnn
    have h2 := hC₂ (y - 1) hYY Qs hQ1
    linarith
  obtain ⟨Pr, hPr⟩ : ∃ Pr : ℕ → Prop, ∀ p : ℕ, Pr p ↔
      (∑ q ∈ (Finset.Icc 1 ⌊xp p ^ β⌋₊).filter (fun q => 2 * p ∣ q),
          apError (((2 * p : ℕ) : ℝ) * xp p) q ≤ xp p / Real.log (xp p) ^ 5) :=
    ⟨_, fun _ => Iff.rfl⟩
  refine ⟨G₀.filter Pr, ?_, ?_⟩
  swap
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨h1, h2⟩ := hp
    have := (hG₀mem p).1 h1
    exact ⟨this.1, this.2.1, this.2.2, (hPr p).1 h2⟩
  set B := G₀.filter (fun p => ¬ Pr p) with hB
  have hsplit : (G₀.filter Pr).card + B.card = G₀.card :=
    Finset.card_filter_add_card_filter_not (s := G₀) Pr
  -- lower bound for the threshold
  have hz1 : 1 ≤ z := by linarith
  have hL_ge : Real.log (y - 1) ≥ L / 2 := by
    have h1 : Real.log (y / 2) ≤ Real.log (y - 1) := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (y / 2) = L - Real.log 2 := by
      rw [Real.log_div hypos.ne' (by norm_num)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h5 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) hy4
    linarith
  have hlogz : Real.log z ≤ L := Real.log_le_log hzpos (by
    rw [← hy6]; calc z = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ 6 := pow_le_pow_right₀ hz1 (by norm_num))
  have hbad : ∀ p ∈ B, z ^ 5 / 4 / L ^ 5 < ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q),
      apError (y - 1) q := by
    intro p hp
    rw [hB, Finset.mem_filter] at hp
    obtain ⟨hpG, hnp⟩ := hp
    rw [hPr] at hnp
    push_neg at hnp
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hnp (hSp p hpG))
    have hlo := hxp_lo p hpG
    have hup := hxp_up p hpG
    have hz5y : z ^ 5 ≤ y := by
      rw [← hy6]; exact pow_le_pow_right₀ hz1 (by norm_num)
    have hz5pos : 1 < z ^ 5 / 4 := by
      have : (17 : ℝ) ^ 5 ≤ z ^ 5 := pow_le_pow_left₀ (by norm_num) hz17 5
      norm_num at this; linarith
    have hx1 : 1 < xp p := by linarith
    have hlx : 0 < Real.log (xp p) := Real.log_pos hx1
    have hlxL : Real.log (xp p) ≤ L := Real.log_le_log (by linarith) (by linarith)
    apply div_le_div₀ (by linarith) hlo (by positivity) (pow_le_pow_left₀ hlx.le hlxL 5)
  have hBsum : (B.card : ℝ) * (z ^ 5 / 4 / L ^ 5) ≤
      3 * (C₂ * (y - 1) / Real.log (y - 1) ^ 7) := by
    have h1 : (B.card : ℝ) * (z ^ 5 / 4 / L ^ 5) =
        ∑ p ∈ B, (z ^ 5 / 4 / L ^ 5) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc ∑ p ∈ B, (z ^ 5 / 4 / L ^ 5)
        ≤ ∑ p ∈ B, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), apError (y - 1) q :=
          Finset.sum_le_sum (fun p hp => (hbad p hp).le)
      _ ≤ ∑ p ∈ G₀, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), apError (y - 1) q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact Finset.sum_nonneg (fun q _ => hnn q)
      _ ≤ _ := hsumG
  have hBsum2 : 3 * (C₂ * (y - 1) / Real.log (y - 1) ^ 7) ≤ 384 * C' * y / L ^ 7 := by
    have hl : (L / 2) ^ 7 ≤ Real.log (y - 1) ^ 7 := pow_le_pow_left₀ (by positivity) hL_ge 7
    have hlpos : 0 < (L / 2) ^ 7 := by positivity
    have h1 : C₂ * (y - 1) / Real.log (y - 1) ^ 7 ≤ C' * y / (L / 2) ^ 7 := by
      apply div_le_div₀ (by positivity) _ hlpos hl
      apply mul_le_mul (le_max_left _ _) (by linarith) (by linarith) hC'0
    have h2 : 3 * (C' * y / (L / 2) ^ 7) = 384 * C' * y / L ^ 7 := by
      field_simp; ring
    linarith
  have hBcard : (B.card : ℝ) ≤ 1536 * C' * z / L ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have hpos : 0 < z ^ 5 / 4 / L ^ 5 := by positivity
    have := mul_lt_mul_of_pos_right hcon hpos
    have e : 1536 * C' * z / L ^ 2 * (z ^ 5 / 4 / L ^ 5) = 384 * C' * y / L ^ 7 := by
      rw [← hy6]; field_simp; ring
    linarith
  have hG₀L : c * z / L ≤ (G₀.card : ℝ) := by
    refine le_trans ?_ hG₀card
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    exact div_le_div_of_nonneg_left (by positivity) hlz hlogz
  have hsplit' : ((G₀.filter Pr).card : ℝ) + B.card = G₀.card := by exact_mod_cast hsplit
  have hfin : 1536 * C' * z / L ^ 2 ≤ c / 2 * z / L := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    have h1 : 3072 * C' / c ≤ L := by linarith
    rw [div_le_iff₀ hc] at h1
    have h := mul_nonneg (mul_nonneg hzpos.le hLpos.le) (sub_nonneg.2 h1)
    have e : c / 2 * z * L ^ 2 - 1536 * C' * z * L = (1 / 2) * (z * L * (L * c - 3072 * C')) := by ring
    linarith
  have : c * z / L - c / 2 * z / L = c / 2 * z / L := by ring
  linarith
