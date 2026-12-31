/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_prop_7_6`, Prove2Me theorem ca6250fb-ee88-58e2-a17e-c025414ea392
  https://prove2.me/theorems/ca6250fb-ee88-58e2-a17e-c025414ea392
Submission f7357b2d-5277-43fe-a935-7eb9669ab035 by vincentmele,
  submitted 2026-12-30 01:24 UTC, accepted 2026-12-30 01:26 UTC.
Statement by vincentmele, published 2026-12-30 00:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop_7_6`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_3_2_moduli
import Theorems.Thm_LarsenShiftedCarmichael_p246r_base
import Theorems.Thm_LarsenShiftedCarmichael_p246r_prop8
import Theorems.Thm_LarsenShiftedCarmichael_p246r_asymp
import Theorems.Thm_LarsenShiftedCarmichael_p246r_qrand
import Theorems.Thm_LarsenShiftedCarmichael_p246r_qsplit

/-!
# Proposition 7.6: the sets `𝒬₁, 𝒬₂` with Properties (2′), (3)–(6), 8 and (7^V)

For large `y`: `𝒬⁽¹⁾` from Lemma 3.2 (`p246r_base`), minus the `O(log)` primes of Property 8 (`p246r_prop8`);
Steps 1–2 (`p246r_qrand`) give `𝒬`, Steps 3–4 (`p246r_qsplit`) give `𝒬₁, 𝒬₂`; the numerical conditions hold for
large `y` (`p246r_asymp`).
-/

namespace LarsenShiftedCarmichael

open Finset Filter

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset Filter

set_option maxHeartbeats 800000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop_7_6 (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 18 - 3 * ι)
    (κ : ℕ) (hκ : 20 ≤ κ) (s : ℕ → ℕ) (Z : ℝ → ℕ) (G : ℝ → ℝ)
    (hG : ∀ᶠ y in Filter.atTop, 1 ≤ G y ∧ G y < s (Z y) ∧ Real.logb 2 (G y) ≤ y ^ ((1 : ℝ) / 2)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₁ Q₂ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧ jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₁.card : ℝ) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₂.card : ℝ) ∧
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ ∧
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) ∧
      Disjoint Q₁ Q₂ ∧ (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) ∧
      (Nat.gcd (s (Z y)) (∏ q ∈ Q₁, q) : ℝ) < (s (Z y) : ℝ) / G y ∧
      (Nat.gcd (s (Z y)) (∏ q ∈ Q₂, q) : ℝ) < (s (Z y) : ℝ) / G y ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) := by
  classical
  obtain ⟨C, hC, y₁, hy₁⟩ := p246r_base t ht htE c hc4 hcK hct ι hι hι'
  have hev := p246r_asymp ι ρ (C / 2) κ hι hι' hρ hρ' (by positivity) hκ
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 ((hev.and hG).and (eventually_ge_atTop y₁))
  refine ⟨y₀, fun y hy => ?_⟩
  obtain ⟨⟨⟨hy1, hL, hL5120, H2, H3, H4, H5, H6, H7, H8, H10, H11, H12, Hrem, Hsplit, H512, H2L⟩,
    hG1, hG2, hG3⟩, hyy₁⟩ := hy₀ y hy
  obtain ⟨ℓ, Q₀', hℓ2, hℓ6, hcard', hQ₀'⟩ := hy₁ y hyy₁
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log y := by linarith
  -- Property 8
  obtain ⟨R, hRsub, hRcard, hR8⟩ := p246r_prop8 (s (Z y)) (G y) hG1 hG2 Q₀' (fun q hq => (hQ₀' q hq).1)
  have hQ₀ : ∀ q ∈ Q₀' \ R, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := by
    intro q hq
    obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := hQ₀' q (Finset.mem_sdiff.1 hq).1
    exact ⟨h1, h2, h3, h5, h6, h7, h8⟩
  have hcard : C / 2 * y / Real.log y ^ 3 ≤ ((Q₀' \ R).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hRsub, Nat.cast_sub (Finset.card_le_card hRsub)]
    have h1 : (R.card : ℝ) ≤ 1 + y ^ ((1 : ℝ) / 2) := by linarith
    have h2 : C * y / Real.log y ^ 3 = C / 2 * y / Real.log y ^ 3 + C / 2 * y / Real.log y ^ 3 := by ring
    linarith
  -- Steps 1–2
  obtain ⟨Q, hQsub, oQlow, oQup, oP4, oP6, oF⟩ := p246r_qrand ι ρ (C / 2) y κ hι hι' hρ hρ' (by positivity)
    hy1 hL H2 H3 H4 H5 H6 H7 H8 H10 H11 H12 ℓ hℓ2 hℓ6 (Q₀' \ R) hQ₀ hcard
  have hQQ : ∀ q ∈ Q, q ∈ Q₀' := fun q hq => (Finset.mem_sdiff.1 (hQsub hq)).1
  -- Steps 3–4
  have hyρ1 : 1 ≤ y ^ ρ := Real.one_le_rpow hy1 hρ.le
  have hm1 : 1 ≤ ⌊y ^ ρ⌋₊ := Nat.one_le_iff_ne_zero.2 (by
    have := Nat.floor_pos.2 hyρ1; omega)
  have hNn : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; have := Nat.ceil_eq_zero.1 h; linarith)
  have hQcard : (Q.card : ℝ) ≤ y := by
    have hsub : Q ⊆ Finset.Icc 1 ⌊y⌋₊ := fun q hq => Finset.mem_Icc.2
      ⟨(hQ₀' q (hQQ q hq)).1.one_lt.le, Nat.le_floor (hQ₀' q (hQQ q hq)).2.2.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (Q.card : ℝ) ≤ ((⌊y⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  have hX₁Q : y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ (Q.card : ℝ) := by
    have hyθρ : y ^ (1 / 6 - 2 * ι + ρ) = y ^ (1 / 6 - 2 * ι) * y ^ ρ := Real.rpow_add hy0 _ ρ
    refine le_trans ?_ oQlow.le
    rw [hyθρ, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have h8 : (256 : ℝ) ≤ Real.log y ^ 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ Real.log y ^ 8 := pow_le_pow_left₀ (by norm_num) hL 8
    have hθ0 : 0 ≤ y ^ (1 / 6 - 2 * ι) := by positivity
    have hLk : 0 ≤ Real.log y ^ κ := by positivity
    calc y ^ (1 / 6 - 2 * ι) * (40 * Real.log y ^ κ) ≤ y ^ (1 / 6 - 2 * ι) * (y ^ ρ * (Real.log y ^ κ * Real.log y ^ 8)) := by
          apply mul_le_mul_of_nonneg_left _ hθ0
          calc 40 * Real.log y ^ κ ≤ 256 * Real.log y ^ κ := by linarith
            _ ≤ Real.log y ^ 8 * Real.log y ^ κ := mul_le_mul_of_nonneg_right h8 hLk
            _ = 1 * (Real.log y ^ κ * Real.log y ^ 8) := by ring
            _ ≤ y ^ ρ * (Real.log y ^ κ * Real.log y ^ 8) := mul_le_mul_of_nonneg_right hyρ1 (by positivity)
      _ = y ^ (1 / 6 - 2 * ι) * y ^ ρ * (Real.log y ^ κ * Real.log y ^ 8) := by ring
  have hsum : 2 * (((Q.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (⌈y⌉₊ : ℕ) + 1) *
      Real.exp (-(y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) / 2 ^ ℓ) / (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ))) < 1 := by
    have hNn1 : ((⌈y⌉₊ : ℕ) : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hc1 : ((Q.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ ≤ (y + 1) ^ ⌊y ^ ρ⌋₊ :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpre : ((Q.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (⌈y⌉₊ : ℕ) + 1 ≤
        (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (show (0 : ℝ) ≤ y ^ ⌊y ^ ρ⌋₊ by positivity)) hNn1
        (by positivity) (by positivity)
      linarith
    have hm : ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ≤ y ^ ρ := Nat.floor_le (by linarith)
    have hden : (2 : ℝ) ^ ℓ * (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ)) ≤ 3072 * y ^ ρ := by
      have h1 : (2 : ℝ) ^ ℓ ≤ 64 := by
        calc (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ6
          _ = 64 := by norm_num
      have h2 : (ℓ : ℝ) ≤ 6 := by exact_mod_cast hℓ6
      have h3 : 8 * (ℓ : ℝ) * (⌊y ^ ρ⌋₊ : ℕ) ≤ 48 * y ^ ρ := by
        have := mul_le_mul (show 8 * (ℓ : ℝ) ≤ 48 by linarith) hm (Nat.cast_nonneg _) (by norm_num)
        linarith
      calc (2 : ℝ) ^ ℓ * (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ)) ≤ 64 * (48 * y ^ ρ) :=
            mul_le_mul h1 h3 (by positivity) (by norm_num)
        _ = 3072 * y ^ ρ := by ring
    have hexp : Real.exp (-(y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) / 2 ^ ℓ) / (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ))) ≤
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_div, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
      have hm1' : (1 : ℝ) ≤ (⌊y ^ ρ⌋₊ : ℕ) := by exact_mod_cast hm1
      calc Real.log y ^ (κ + 8) * (2 ^ ℓ * (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ))) ≤ Real.log y ^ (κ + 8) * (3072 * y ^ ρ) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 3072 * y ^ ρ * Real.log y ^ (κ + 8) := by ring
    calc _ ≤ 2 * ((y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1) *
          Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpre (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
      _ < 1 := Hsplit
  obtain ⟨Q₁, Q₂, h1, h2, hdisj, hAdisj, hQ₁, hQ₂, V12, V21⟩ := p246r_qsplit y (y ^ ρ)
    (y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8)) hy1 Q
    (fun q hq => ⟨(hQ₀' q (hQQ q hq)).1, (hQ₀' q (hQQ q hq)).2.2.1⟩) ℓ ⌊y ^ ρ⌋₊ ⌈y⌉₊ (by omega)
    (fun q hq => (hQ₀' q (hQQ q hq)).2.2.2.2.2.2.1) oP6 hNn oF hX₁Q hsum
  -- the conclusions
  have hU : ∀ q ∈ Q₁ ∪ Q₂, q ∈ Q := fun q hq => by
    rcases Finset.mem_union.1 hq with h | h
    · exact h1 h
    · exact h2 h
  have hV : y ^ (1 / 6 - 4 * ι) ≤ y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) / 2 ^ (ℓ + 3) := by
    have h512 : (2 : ℝ) ^ (ℓ + 3) ≤ 512 := by
      calc (2 : ℝ) ^ (ℓ + 3) ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 512 := by norm_num
    have e : y ^ (1 / 6 - 4 * ι) = y ^ (1 / 6 - 2 * ι) / y ^ (2 * ι) := by
      rw [← Real.rpow_sub hy0]; ring_nf
    rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc Real.log y ^ (κ + 8) * 2 ^ (ℓ + 3) ≤ Real.log y ^ (κ + 8) * 512 :=
          mul_le_mul_of_nonneg_left h512 (by positivity)
      _ = 512 * Real.log y ^ (κ + 8) := by ring
      _ ≤ y ^ (2 * ι) := H512
  have hlowQ : y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q.card : ℝ) / 2 ^ ℓ / 2 := by
    have h64 : (2 : ℝ) ^ ℓ ≤ 64 := by
      calc (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ6
        _ = 64 := by norm_num
    have hpos : 0 < y ^ (1 / 6 - 2 * ι + ρ) := by positivity
    calc y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ y ^ (1 / 6 - 2 * ι + ρ) / (40 * Real.log y ^ κ) / 64 / 2 := by
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
          apply mul_le_mul_of_nonneg_left _ hpos.le
          calc 40 * Real.log y ^ κ * (64 * 2) = Real.log y ^ κ * 5120 := by ring
            _ ≤ Real.log y ^ κ * Real.log y := mul_le_mul_of_nonneg_left hL5120 (by positivity)
      _ ≤ (Q.card : ℝ) / 64 / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact div_le_div_of_nonneg_right oQlow.le (by norm_num)
      _ ≤ (Q.card : ℝ) / 2 ^ ℓ / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h64
  refine ⟨ℓ, Q₁, Q₂, hℓ2, hℓ6, fun q hq => ?_, le_trans hlowQ hQ₁.le, le_trans hlowQ hQ₂.le, ?_, ?_, ?_,
    hdisj, ?_, hR8 Q₁ (h1.trans hQsub), hR8 Q₂ (h2.trans hQsub), fun S hS hSR χ hχ β =>
      le_trans hV (V12 S hS hSR χ hχ β), fun S hS hSR χ hχ β => le_trans hV (V21 S hS hSR χ hχ β)⟩
  · obtain ⟨hqp, hqy4, hqy, hqc, hodd, hsq, hℓq, hpf⟩ := hQ₀' q (hQQ q (hU q hq))
    have hjac := ((lemma_3_2_moduli t ht htE c hc4 hcK hct ι hι).2 q hqp hqc)
    refine ⟨hqp, le_trans ?_ hqy4, hqy, hqc, hjac.1, hjac.2, hodd, hsq, hℓq, hpf⟩
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    have h1 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    have h2 : Real.log y ^ 4 ≤ Real.log y ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc Real.log y ^ 4 = 1 * Real.log y ^ 4 := (one_mul _).symm
      _ ≤ 2 ^ ℓ * Real.log y ^ 10 := mul_le_mul h1 h2 (by positivity) (by positivity)
  · have hcu : (Q₁.card : ℝ) + Q₂.card ≤ Q.card := by
      have := Finset.card_union_of_disjoint hdisj
      have h3 := Finset.card_le_card (Finset.union_subset h1 h2)
      rw [this] at h3
      exact_mod_cast h3
    have h1' : 1 ≤ y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (Q₁.card : ℝ) + Q₂.card ≤ Q.card := hcu
      _ ≤ y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + 1 := oQup.le
      _ ≤ y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) := by
          linarith
      _ = y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ := by field_simp; ring
  · refine le_trans ?_ oP4
    exact_mod_cast Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.union_subset h1 h2))
  · intro p hp
    have hsub : (Q₁ ∪ Q₂).filter (fun q => p ∣ (q - 1) / 2) ⊆
        Q.filter (fun q => p ∈ ((q - 1) / 2).primeFactors) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      have hq3 := hU q hq1
      have hm0 : (q - 1) / 2 ≠ 0 := by
        obtain ⟨j, hj⟩ := (hQ₀' q (hQQ q hq3)).2.2.2.2.1
        omega
      exact Finset.mem_filter.2 ⟨hq3, Nat.mem_primeFactors.2 ⟨hp, hq2, hm0⟩⟩
    have := Finset.card_le_card hsub
    calc (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ (⌊y ^ ρ⌋₊ : ℕ) := by
          exact_mod_cast le_trans this (oP6 p)
      _ ≤ y ^ ρ := Nat.floor_le (by linarith)
  · intro q₁ hq₁ q₂ hq₂
    have hm1 : (q₁ - 1) / 2 ≠ 0 := by
      obtain ⟨j, hj⟩ := (hQ₀' q₁ (hQQ q₁ (h1 hq₁))).2.2.2.2.1
      omega
    have hm2 : (q₂ - 1) / 2 ≠ 0 := by
      obtain ⟨j, hj⟩ := (hQ₀' q₂ (hQQ q₂ (h2 hq₂))).2.2.2.2.1
      omega
    exact (Nat.disjoint_primeFactors hm1 hm2).1 (hAdisj q₁ hq₁ q₂ hq₂)
