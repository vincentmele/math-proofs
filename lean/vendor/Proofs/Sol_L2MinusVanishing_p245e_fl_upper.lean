/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_upper`, Prove2Me theorem 452beff1-7e5f-51d5-92eb-bc5ad5b535e7
  https://prove2.me/theorems/452beff1-7e5f-51d5-92eb-bc5ad5b535e7
Submission 210f3606-6250-40b5-bf24-355e12b5dd09 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:10 UTC.
Statement by vincentmele, published 2026-12-27 01:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_upper`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_w
import Theorems.Thm_L2MinusVanishing_p245e_fl_rankin
import Theorems.Thm_L2MinusVanishing_p245e_fl_sift
import Theorems.Thm_L2MinusVanishing_p245e_fl_polylog
import Theorems.Thm_L2MinusVanishing_p245e_fl_rem

open L2MinusVanishing

namespace P245Eu

private lemma rem_arith (LX L X K' Mc cW κ κ₁ U U' : ℝ) (m : ℕ) (hLX : 1 ≤ LX) (hL : 1 ≤ L) (hX : 0 < X)
    (hMc : 0 < Mc) (hcW : 0 < cW) (hK : 0 ≤ K') (hκ : 0 < κ)
    (hU' : 2 * U + 2 * κ₁ + m + 1 ≤ U') :
    Real.sqrt (K' * X / LX ^ (κ + U')) * Real.sqrt (2 * L * Mc * X * LX ^ (m + 1)) ≤
      Real.sqrt (2 * K' * Mc) / cW * L * LX ^ (-U) * (X * (cW * LX ^ (-κ₁))) := by
  have hLX0 : 0 < LX := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  have hT0 : 0 ≤ Real.sqrt (2 * K' * Mc) / cW * L * LX ^ (-U) * (X * (cW * LX ^ (-κ₁))) := by positivity
  apply Real.sqrt_le_iff.2 ⟨hT0, ?_⟩
  have e1 : K' * X / LX ^ (κ + U') * (2 * L * Mc * X * LX ^ (m + 1)) =
      2 * K' * Mc * L * X ^ 2 * (LX ^ (m + 1) * LX ^ (-(κ + U'))) := by
    rw [Real.rpow_neg hLX0.le]; field_simp
  have e2 : LX ^ (m + 1) * LX ^ (-(κ + U')) = LX ^ ((m : ℝ) + 1 - (κ + U')) := by
    rw [show LX ^ (m + 1) = LX ^ (((m + 1 : ℕ)) : ℝ) from (Real.rpow_natCast LX (m + 1)).symm,
      ← Real.rpow_add hLX0]
    congr 1; push_cast; ring
  have hexp : LX ^ ((m : ℝ) + 1 - (κ + U')) ≤ LX ^ (-(2 * U + 2 * κ₁)) :=
    Real.rpow_le_rpow_of_exponent_le hLX (by linarith)
  have hsq : (Real.sqrt (2 * K' * Mc) / cW * L * LX ^ (-U) * (X * (cW * LX ^ (-κ₁)))) ^ 2 =
      2 * K' * Mc * L ^ 2 * X ^ 2 * LX ^ (-(2 * U + 2 * κ₁)) := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * K' * Mc)
    have h1 : (LX ^ (-U)) ^ 2 * (LX ^ (-κ₁)) ^ 2 = LX ^ (-(2 * U + 2 * κ₁)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (LX ^ (-κ₁)), ← Real.rpow_mul hLX0.le,
        ← Real.rpow_mul hLX0.le, ← Real.rpow_add hLX0]
      congr 1; push_cast; ring
    calc (Real.sqrt (2 * K' * Mc) / cW * L * LX ^ (-U) * (X * (cW * LX ^ (-κ₁)))) ^ 2
        = (Real.sqrt (2 * K' * Mc)) ^ 2 * L ^ 2 * X ^ 2 * ((LX ^ (-U)) ^ 2 * (LX ^ (-κ₁)) ^ 2) *
          (cW / cW) ^ 2 := by field_simp
      _ = _ := by rw [hs, h1, div_self hcW.ne']; ring
  rw [hsq, e1, e2]
  have hA : 0 ≤ 2 * K' * Mc * L * X ^ 2 := by positivity
  calc 2 * K' * Mc * L * X ^ 2 * LX ^ ((m : ℝ) + 1 - (κ + U'))
      ≤ 2 * K' * Mc * L * X ^ 2 * LX ^ (-(2 * U + 2 * κ₁)) :=
        mul_le_mul_of_nonneg_left hexp hA
    _ ≤ 2 * K' * Mc * L ^ 2 * X ^ 2 * LX ^ (-(2 * U + 2 * κ₁)) := by
        have : 0 ≤ 2 * K' * Mc * X ^ 2 * LX ^ (-(2 * U + 2 * κ₁)) := by positivity
        nlinarith

open Classical in
private lemma large_case (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L κ α A₁ A₀' U C₀' K' Y Kb κ₁ cW Mc : ℝ)
    (m b : ℕ) (y U' : ℝ)
    (hA₁ : 1 ≤ A₁) (hX : 1 ≤ Real.log X) (hX1 : 1 < X) (hL : 1 ≤ L) (hκ : 0 < κ)
    (hΩ1 : Omega1 ω A₁) (hV : VanishesOff P ω) (hR0 : CondR0 A P ω X L A₀')
    (hR1 : CondR1 A P ω X κ α U' C₀' K') (hU' : 2 * U + 2 * κ₁ + m + 1 ≤ U')
    (hm : 9 * A₀' ≤ m) (hA₀' : 1 ≤ A₀')
    (hMc : ∀ y' : ℝ, 2 ≤ y' → ∀ D : Finset ℕ, (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y') →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ Mc * Real.log y' ^ m) (hMc0 : 0 < Mc)
    (hcW : 0 < cW) (hκ₁ : 0 ≤ κ₁) (hY : 1 ≤ Y)
    (hWrat : ∀ z' z : ℝ, 2 ≤ z' → z' ≤ z → z ≤ z' ^ b → sieveW ω z' ≤ Kb * sieveW ω z)
    (hWlow : ∀ z : ℝ, 2 ≤ z → cW * Real.log z ^ (-κ₁) ≤ sieveW ω z)
    (hRk : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) → ∀ z y : ℝ, 2 ≤ z → (∀ p ∈ Q, (p : ℝ) < z) → z ^ Y ≤ y →
      (1 / 2 : ℝ) * ∏ p ∈ Q, (1 - ω p / p)⁻¹ ≤
        ∑ l ∈ (∏ p ∈ Q, p).divisors,
          if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0)
    (hy : y = X ^ α * Real.log X ^ (-C₀') / 2) (hy2 : 2 ≤ y) (hyX : y ≤ X)
    (hyz : X ^ (α / (2 * Y)) ≤ y ^ (1 / Y)) (hyY : (2 : ℝ) ^ Y ≤ y) (hb : 2 * Y / α ≤ b)
    (hα : 0 < α) (hα1 : α ≤ 1) (hK0 : 0 ≤ K')
    (z : ℝ) (hz2 : 2 ≤ z) (hzX : z ≤ X) :
    (siftedCount A P z : ℝ) ≤
      Kb * max 2 (Real.sqrt (2 * K' * Mc) / cW) * (X * sieveW ω z) * (1 + L * Real.log X ^ (-U)) := by
  have hX0 : 0 < X := by linarith
  have hLX0 : 0 < Real.log X := by linarith
  have hYpos : 0 < Y := by linarith
  set z₁ : ℝ := y ^ (1 / Y) with hz₁
  have hy0 : 0 < y := by linarith
  have hz₁2 : 2 ≤ z₁ := by
    have : (2 : ℝ) ^ Y ≤ y := hyY
    calc (2 : ℝ) = ((2 : ℝ) ^ Y) ^ (1 / Y) := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; simp
      _ ≤ y ^ (1 / Y) := Real.rpow_le_rpow (by positivity) this (by positivity)
  set z' : ℝ := min z z₁ with hz'
  have hz'2 : 2 ≤ z' := le_min hz2 hz₁2
  have hz'z : z' ≤ z := min_le_left _ _
  have hz'z₁ : z' ≤ z₁ := min_le_right _ _
  -- the sifting set
  set Qs : Finset ℕ := (Finset.range ⌈z'⌉₊).filter (fun p : ℕ => p.Prime ∧ p ∈ P ∧ 0 < ω p) with hQs
  have hQsmem : ∀ p ∈ Qs, p.Prime ∧ p ∈ P ∧ 0 < ω p ∧ (p : ℝ) < z' := by
    intro p hp
    rw [hQs, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2, Nat.lt_ceil.1 hp.1⟩
  have hQsΩ : ∀ p ∈ Qs, p.Prime ∧ 0 < ω p ∧ ω p < p := by
    intro p hp
    obtain ⟨hpp, _, hpω, _⟩ := hQsmem p hp
    refine ⟨hpp, hpω, ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h := (hΩ1 p hpp).2
    have hA0 : 0 < 1 / A₁ := by positivity
    have : ω p / p < 1 := by linarith
    rwa [div_lt_one hp0] at this
  -- W z' as a product over Qs
  have hWprod : sieveW ω z' = ∏ p ∈ Qs, (1 - ω p / p) := by
    unfold sieveW
    symm
    apply Finset.prod_subset
    · intro p hp
      obtain ⟨hpp, _, _, hpz⟩ := hQsmem p hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_ceil.2 hpz, hpp, hpz⟩
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      have hω0 : ω p = 0 := by
        by_cases hpP : p ∈ P
        · have h1 := (hΩ1 p hp.2.1).1
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
          have : 0 ≤ ω p := by
            have := mul_nonneg h1 hp0.le
            rwa [div_mul_cancel₀ _ hp0.ne'] at this
          by_contra hne
          apply hnot
          simp only [hQs, Finset.mem_filter, Finset.mem_range]
          exact ⟨hp.1, hp.2.1, hpP, lt_of_le_of_ne this (Ne.symm hne)⟩
        · exact hV p hp.2.1 hpP
      rw [hω0]; simp
  have hWpos : ∀ z : ℝ, 0 < sieveW ω z := by
    intro z
    unfold sieveW
    apply Finset.prod_pos
    intro p hp
    simp only [Finset.mem_filter] at hp
    have := (hΩ1 p hp.2.1).2
    have hA0 : 0 < 1 / A₁ := by positivity
    linarith
  have hWz' := hWpos z'
  -- sifted count bound
  have hcnt : (siftedCount A P z : ℝ) ≤ ((A.filter (fun a : ℤ => ∀ p ∈ Qs, ¬ (p : ℤ) ∣ a)).card : ℝ) := by
    unfold siftedCount
    apply Nat.cast_le.2
    apply Multiset.card_le_card
    apply Multiset.monotone_filter_right
    intro a ha p hp
    obtain ⟨hpp, hpP, _, hpz⟩ := hQsmem p hp
    exact ha p hpp hpP (lt_of_lt_of_le hpz hz'z)
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hsift := L2MinusVanishing.p245e_fl_sift A ω X y hy1 Qs hQsΩ
  have hrk := hRk Qs (fun p hp => (hQsmem p hp).1) z' y hz'2 (fun p hp => (hQsmem p hp).2.2.2)
    (by
      calc z' ^ Y ≤ z₁ ^ Y := Real.rpow_le_rpow (by linarith) hz'z₁ hYpos.le
        _ = y := by rw [hz₁, ← Real.rpow_mul hy0.le]; field_simp; simp)
  have hinv : ∏ p ∈ Qs, (1 - ω p / p)⁻¹ = (sieveW ω z')⁻¹ := by
    rw [hWprod, Finset.prod_inv_distrib]
  rw [hinv] at hrk
  set Ssum := ∑ l ∈ (∏ p ∈ Qs, p).divisors,
      (if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0) with hSsum
  have hSpos : 0 < Ssum := lt_of_lt_of_le (by positivity) hrk
  have hxS : X / Ssum ≤ 2 * (X * sieveW ω z') := by
    calc X / Ssum ≤ X / ((1 / 2) * (sieveW ω z')⁻¹) := div_le_div_of_nonneg_left hX0.le (by positivity) hrk
      _ = 2 * (X * sieveW ω z') := by field_simp
  -- remainder
  have hyr : y < X ^ α * Real.log X ^ (-C₀') := by
    have : 0 < X ^ α * Real.log X ^ (-C₀') := by positivity
    rw [hy]; linarith
  have hrem := L2MinusVanishing.p245e_fl_rem A P ω X L κ α A₀' U' C₀' K' y m Mc hX hy2 hyX hyr hL hm hA₀'
    hMc hMc0 hR0 hR1 Qs (fun p hp => ⟨(hQsmem p hp).1, (hQsmem p hp).2.1⟩)
  have hrem2 := rem_arith (Real.log X) L X K' Mc cW κ κ₁ U U' m hX hL hX0 hMc0 hcW hK0 hκ hU'
  -- lower bound for W z'
  have hlogz' : Real.log z' ≤ Real.log X := by
    refine Real.log_le_log (by linarith) ?_
    exact hz'z.trans hzX
  have hWlowX : cW * Real.log X ^ (-κ₁) ≤ sieveW ω z' := by
    refine le_trans ?_ (hWlow z' hz'2)
    apply mul_le_mul_of_nonneg_left _ hcW.le
    have hl2 : 0 < Real.log z' := Real.log_pos (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hl2 hlogz' (by linarith)
  set Br := Real.sqrt (2 * K' * Mc) / cW with hBr
  have hBr0 : 0 ≤ Br := by positivity
  have hremW : Real.sqrt (K' * X / Real.log X ^ (κ + U')) * Real.sqrt (2 * L * Mc * X * Real.log X ^ (m + 1)) ≤
      Br * L * Real.log X ^ (-U) * (X * sieveW ω z') := by
    refine hrem2.trans ?_
    have : 0 ≤ Br * L * Real.log X ^ (-U) := by positivity
    calc Br * L * Real.log X ^ (-U) * (X * (cW * Real.log X ^ (-κ₁)))
        ≤ Br * L * Real.log X ^ (-U) * (X * sieveW ω z') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWlowX hX0.le) this
      _ = _ := rfl
  have hS' : (siftedCount A P z : ℝ) ≤ sieveW ω z' * X * (2 + Br * L * Real.log X ^ (-U)) := by
    have := hsift
    have hr := hrem
    calc (siftedCount A P z : ℝ) ≤ _ := hcnt
      _ ≤ X / Ssum + ∑ d ∈ (∏ p ∈ Qs, p).divisors,
          (if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0) := hsift
      _ ≤ 2 * (X * sieveW ω z') + Br * L * Real.log X ^ (-U) * (X * sieveW ω z') :=
          add_le_add hxS (hr.trans hremW)
      _ = sieveW ω z' * X * (2 + Br * L * Real.log X ^ (-U)) := by ring
  -- compare W z' and W z
  have hzb : z ≤ z' ^ b := by
    by_cases hzz : z ≤ z₁
    · have : z' = z := min_eq_left hzz
      rw [this]
      calc z = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ b := by
            apply pow_le_pow_right₀ (by linarith)
            have : (1 : ℝ) ≤ b := by
              have h1 : 0 < 2 * Y / α := by positivity
              have h2 : 2 ≤ 2 * Y / α := by
                rw [le_div_iff₀ hα]; nlinarith
              linarith
            exact_mod_cast this
    · push_neg at hzz
      have : z' = z₁ := min_eq_right hzz.le
      rw [this]
      calc z ≤ X := hzX
        _ = (X ^ (α / (2 * Y))) ^ (2 * Y / α) := by
            rw [← Real.rpow_mul hX0.le]; field_simp; simp
        _ ≤ z₁ ^ (2 * Y / α) := Real.rpow_le_rpow (by positivity) hyz (by positivity)
        _ ≤ z₁ ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hb
        _ = z₁ ^ b := Real.rpow_natCast _ _
  have hWz := hWrat z' z hz'2 hz'z hzb
  have hWzpos := hWpos z
  have hKb : 0 ≤ Kb := by
    by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hWzpos
    linarith
  have hlogpow : 0 ≤ Real.log X ^ (-U) := by positivity
  calc (siftedCount A P z : ℝ) ≤ sieveW ω z' * X * (2 + Br * L * Real.log X ^ (-U)) := hS'
    _ ≤ (Kb * sieveW ω z) * X * (2 + Br * L * Real.log X ^ (-U)) := by
        have h2 : 0 ≤ 2 + Br * L * Real.log X ^ (-U) := by
          have : 0 ≤ Br * L * Real.log X ^ (-U) := mul_nonneg (mul_nonneg hBr0 (by linarith)) hlogpow
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWz hX0.le) h2
    _ ≤ (Kb * sieveW ω z) * X * (max 2 Br * (1 + L * Real.log X ^ (-U))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hKb hWzpos.le) hX0.le)
        have h1 : 2 ≤ max 2 Br := le_max_left _ _
        have h2 : Br ≤ max 2 Br := le_max_right _ _
        have h3 : 0 ≤ L * Real.log X ^ (-U) := mul_nonneg (by linarith) hlogpow
        have : Br * (L * Real.log X ^ (-U)) ≤ max 2 Br * (L * Real.log X ^ (-U)) :=
          mul_le_mul_of_nonneg_right h2 h3
        have e : max 2 Br * (1 + L * Real.log X ^ (-U)) =
            max 2 Br + max 2 Br * (L * Real.log X ^ (-U)) := by ring
        have e2 : Br * L * Real.log X ^ (-U) = Br * (L * Real.log X ^ (-U)) := by ring
        rw [e, e2]
        linarith
    _ = Kb * max 2 Br * (X * sieveW ω z) * (1 + L * Real.log X ^ (-U)) := by ring

private lemma exists_X0 (a c : ℝ) (ha : 0 < a) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → Real.log X ^ c ≤ X ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop c ha).def (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have h1 := hX₀ X (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact h1

private lemma y_good (α Y C₀' : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hY : 1 ≤ Y) (hC : 0 < C₀') :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      1 ≤ Real.log X ∧ 2 ≤ X ^ α * Real.log X ^ (-C₀') / 2 ∧ X ^ α * Real.log X ^ (-C₀') / 2 ≤ X ∧
      X ^ (α / (2 * Y)) ≤ (X ^ α * Real.log X ^ (-C₀') / 2) ^ (1 / Y) ∧
      (2 : ℝ) ^ Y ≤ X ^ α * Real.log X ^ (-C₀') / 2 := by
  obtain ⟨X₁, hX₁⟩ := exists_X0 (α / 4) C₀' (by positivity)
  have hc4 : ∀ᶠ X : ℝ in Filter.atTop, 4 ≤ X ^ (α / 4) :=
    (tendsto_rpow_atTop (by positivity : 0 < α / 4)).eventually_ge_atTop 4
  have hcY : ∀ᶠ X : ℝ in Filter.atTop, (2 : ℝ) ^ Y ≤ X ^ (α / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < α / 2)).eventually_ge_atTop _
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1 (hc4.and hcY)
  refine ⟨max (max X₁ X₂) (Real.exp 1), le_max_right _ _, ?_⟩
  intro X hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX1' : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2' : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hlog1 : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at this
  have hLX0 : 0 < Real.log X := by linarith
  obtain ⟨h4, hY2⟩ := hX₂ X hX2'
  have hb := hX₁ X hX1'
  have hY0 : 0 < Y := by linarith
  -- y ≥ X^(α/2)
  have hLC : Real.log X ^ (-C₀') = (Real.log X ^ C₀')⁻¹ := Real.rpow_neg hLX0.le _
  have hXa4 : 0 < X ^ (α / 4) := Real.rpow_pos_of_pos hX0 _
  have hXα : X ^ α = X ^ (α / 4) * X ^ (3 * α / 4) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hXα2 : X ^ (3 * α / 4) = X ^ (α / 2) * X ^ (α / 4) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hy_ge : X ^ (α / 2) ≤ X ^ α * Real.log X ^ (-C₀') / 2 := by
    rw [hLC, hXα, hXα2]
    have hCpos : 0 < Real.log X ^ C₀' := Real.rpow_pos_of_pos hLX0 _
    have h1 : X ^ (α / 4) * (X ^ (α / 2) * X ^ (α / 4)) * (Real.log X ^ C₀')⁻¹ / 2 ≥
        X ^ (α / 4) * (X ^ (α / 2) * X ^ (α / 4)) * (X ^ (α / 4))⁻¹ / 2 := by
      have := inv_anti₀ hCpos hb
      have hnn : 0 ≤ X ^ (α / 4) * (X ^ (α / 2) * X ^ (α / 4)) := by positivity
      have := mul_le_mul_of_nonneg_left this hnn
      linarith
    have h2 : X ^ (α / 4) * (X ^ (α / 2) * X ^ (α / 4)) * (X ^ (α / 4))⁻¹ / 2 =
        X ^ (α / 2) * X ^ (α / 4) / 2 := by field_simp
    rw [h2] at h1
    have hX2' : 0 < X ^ (α / 2) := Real.rpow_pos_of_pos hX0 _
    nlinarith
  have hy_le : X ^ α * Real.log X ^ (-C₀') / 2 ≤ X := by
    have h1 : Real.log X ^ (-C₀') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)
    have h2 : X ^ α ≤ X := by
      calc X ^ α ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ), hXe]) hα1
        _ = X := Real.rpow_one X
    have h3 : 0 < X ^ α := Real.rpow_pos_of_pos hX0 _
    nlinarith [Real.rpow_nonneg hLX0.le (-C₀')]
  have h2Y : (2 : ℝ) ≤ 2 ^ Y := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ Y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hY
  have hyY : (2 : ℝ) ^ Y ≤ X ^ α * Real.log X ^ (-C₀') / 2 := hY2.trans hy_ge
  refine ⟨hlog1, h2Y.trans hyY, hy_le, ?_, hyY⟩
  calc X ^ (α / (2 * Y)) = (X ^ (α / 2)) ^ (1 / Y) := by
        rw [← Real.rpow_mul hX0.le]; congr 1; field_simp
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hy_ge (by positivity)


open Classical in
private lemma small_case (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L A₀' A₁ κ₁ cW U X₀ z : ℝ)
    (hA₁ : 1 ≤ A₁) (hX1 : 1 < X) (hL : 1 ≤ L) (hΩ1 : Omega1 ω A₁) (hR0 : CondR0 A P ω X L A₀')
    (hWlow : ∀ z : ℝ, 2 ≤ z → cW * Real.log z ^ (-κ₁) ≤ sieveW ω z) (hcW : 0 < cW) (hκ₁ : 0 ≤ κ₁)
    (hU : 1 ≤ U) (hlogX₀ : 1 ≤ Real.log X₀) (hX₀0 : 0 < X₀) (hX : X < X₀) (hz2 : 2 ≤ z) (hzX : z ≤ X) :
    (siftedCount A P z : ℝ) ≤
      ((X₀ + X₀ * Real.log X₀ + 1) * Real.log X₀ ^ (κ₁ + U) / cW) *
        (X * sieveW ω z) * (1 + L * Real.log X ^ (-U)) := by
  have hX0 : 0 < X := by linarith
  have hLX0 : 0 < Real.log X := Real.log_pos hX1
  have hLXle : Real.log X ≤ Real.log X₀ := Real.log_le_log hX0 hX.le
  have hlp : 0 < Real.log X₀ := by linarith
  have hWnn : 0 ≤ sieveW ω z := by
    unfold sieveW
    apply Finset.prod_nonneg
    intro p hp
    simp only [Finset.mem_filter] at hp
    have := (hΩ1 p hp.2.1).2
    have hA0 : 0 < 1 / A₁ := by positivity
    linarith
  have hsyn : 0 ≤ X * sieveW ω z := mul_nonneg hX0.le hWnn
  have hcard : (siftedCount A P z : ℝ) ≤ X + L * (X * Real.log X + 1) := by
    have h1 : (siftedCount A P z : ℝ) ≤ (Multiset.card A : ℝ) := by
      unfold siftedCount
      exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
    have hR := hR0 1 squarefree_one (by intro p hp; simp at hp)
    have hc1 : (multCount A 1 : ℝ) = (Multiset.card A : ℝ) := by
      unfold multCount
      simp
    unfold sieveRem at hR
    have hom : omegaSq ω 1 = 1 := by unfold omegaSq; simp
    rw [hc1, hom] at hR
    simp only [Nat.cast_one, div_one, one_mul, Nat.primeFactors_one, Finset.card_empty, pow_zero, mul_one] at hR
    have := (abs_le.1 hR).2
    linarith
  set T₀ : ℝ := X₀ + X₀ * Real.log X₀ + 1 with hT₀
  have hT₀0 : 0 ≤ T₀ := by
    have : 0 ≤ X₀ * Real.log X₀ := mul_nonneg hX₀0.le hlp.le
    rw [hT₀]; linarith
  have hT : X + L * (X * Real.log X + 1) ≤ L * T₀ := by
    have h1 : X ≤ L * X := by
      have := mul_le_mul_of_nonneg_right hL hX0.le
      linarith
    have h3 : X * Real.log X ≤ X₀ * Real.log X₀ := mul_le_mul hX.le hLXle hLX0.le hX₀0.le
    have : L * (X * Real.log X + 1) + X ≤ L * (X₀ * Real.log X₀ + 1) + L * X₀ := by
      have e1 : L * (X * Real.log X + 1) ≤ L * (X₀ * Real.log X₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e2 : X ≤ L * X₀ := h1.trans (mul_le_mul_of_nonneg_left hX.le (by linarith))
      linarith
    have e : L * T₀ = L * (X₀ * Real.log X₀ + 1) + L * X₀ := by rw [hT₀]; ring
    rw [e]; linarith
  have hWz : cW * Real.log X₀ ^ (-κ₁) ≤ sieveW ω z := by
    refine le_trans ?_ (hWlow z hz2)
    apply mul_le_mul_of_nonneg_left _ hcW.le
    have hl2 : 0 < Real.log z := Real.log_pos (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hl2 (Real.log_le_log (by linarith) (hzX.trans hX.le)) (by linarith)
  have hLU : Real.log X₀ ^ (-U) ≤ Real.log X ^ (-U) :=
    Real.rpow_le_rpow_of_nonpos hLX0 hLXle (by linarith)
  have hrhs : cW * Real.log X₀ ^ (-κ₁) * (L * Real.log X₀ ^ (-U)) ≤
      X * sieveW ω z * (1 + L * Real.log X ^ (-U)) := by
    have h1 : cW * Real.log X₀ ^ (-κ₁) ≤ X * sieveW ω z := by
      have : sieveW ω z ≤ X * sieveW ω z := by
        have := mul_le_mul_of_nonneg_right hX1.le hWnn
        linarith
      linarith
    have h2 : L * Real.log X₀ ^ (-U) ≤ 1 + L * Real.log X ^ (-U) := by
      have := mul_le_mul_of_nonneg_left hLU (by linarith : 0 ≤ L)
      linarith
    have h3 : 0 ≤ L * Real.log X₀ ^ (-U) := mul_nonneg (by linarith) (Real.rpow_nonneg hlp.le _)
    exact mul_le_mul h1 h2 h3 hsyn
  have hBs' : L * T₀ ≤ (T₀ * Real.log X₀ ^ (κ₁ + U) / cW) *
      (cW * Real.log X₀ ^ (-κ₁) * (L * Real.log X₀ ^ (-U))) := by
    have e : (T₀ * Real.log X₀ ^ (κ₁ + U) / cW) *
        (cW * Real.log X₀ ^ (-κ₁) * (L * Real.log X₀ ^ (-U))) = T₀ * L *
        (Real.log X₀ ^ (κ₁ + U) * Real.log X₀ ^ (-κ₁) * Real.log X₀ ^ (-U)) := by
      field_simp
    have e2 : Real.log X₀ ^ (κ₁ + U) * Real.log X₀ ^ (-κ₁) * Real.log X₀ ^ (-U) = 1 := by
      rw [← Real.rpow_add hlp, ← Real.rpow_add hlp]; simp
    rw [e, e2]; linarith
  have hBs0 : 0 ≤ T₀ * Real.log X₀ ^ (κ₁ + U) / cW := by
    have : 0 ≤ Real.log X₀ ^ (κ₁ + U) := Real.rpow_nonneg hlp.le _
    positivity
  have hfac : 0 ≤ 1 + L * Real.log X ^ (-U) := by
    have : 0 ≤ L * Real.log X ^ (-U) := mul_nonneg (by linarith) (Real.rpow_nonneg hLX0.le _)
    linarith
  calc (siftedCount A P z : ℝ) ≤ X + L * (X * Real.log X + 1) := hcard
    _ ≤ L * T₀ := hT
    _ ≤ (T₀ * Real.log X₀ ^ (κ₁ + U) / cW) *
        (cW * Real.log X₀ ^ (-κ₁) * (L * Real.log X₀ ^ (-U))) := hBs'
    _ ≤ (T₀ * Real.log X₀ ^ (κ₁ + U) / cW) * (X * sieveW ω z * (1 + L * Real.log X ^ (-U))) :=
        mul_le_mul_of_nonneg_left hrhs hBs0
    _ = _ := by ring

end P245Eu

open P245Eu in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_upper (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ B : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X →
        (siftedCount A P z : ℝ) ≤ B * (X * sieveW ω z) * (1 + L * Real.log X ^ (-U)) := by
  obtain ⟨Kw, κ₁, cW, hκ₁, hcW, hW⟩ := L2MinusVanishing.p245e_fl_w κ A₁ A₂ hκ hA₁ hA₂
  obtain ⟨Y, hY1, hRk⟩ := L2MinusVanishing.p245e_fl_rankin κ A₁ A₂ hκ hA₁ hA₂
  set m : ℕ := ⌈9 * A₀'⌉₊ with hm
  obtain ⟨Mc, hMc0, hMc⟩ := L2MinusVanishing.p245e_fl_polylog m
  have hm9 : 9 * A₀' ≤ m := Nat.le_ceil _
  set U' : ℝ := max 1 (2 * U + 2 * κ₁ + m + 1) with hU'
  have hU'1 : 1 ≤ U' := le_max_left _ _
  have hU'2 : 2 * U + 2 * κ₁ + m + 1 ≤ U' := le_max_right _ _
  set C₀' : ℝ := C₀ U' with hC₀'
  set K' : ℝ := K U' with hK'
  set b : ℕ := ⌈2 * Y / α⌉₊ with hb
  have hbb : 2 * Y / α ≤ b := Nat.le_ceil _
  by_cases hC : 0 < C₀ U'
  swap
  · exact ⟨0, fun A P ω X L hX1 hL hV hΩ1 hΩ2 hR0 hR1 z hz2 hzX => absurd (hR1 U' hU'1).1 hC⟩
  obtain ⟨X₀, hX₀e, hX₀⟩ := y_good α Y C₀' hα hα1 hY1 hC
  have hX₀0 : 0 < X₀ := lt_of_lt_of_le (Real.exp_pos 1) hX₀e
  have hlogX₀ : 1 ≤ Real.log X₀ := by
    have := Real.log_le_log (Real.exp_pos 1) hX₀e
    rwa [Real.log_exp] at this
  set T₀ : ℝ := X₀ + X₀ * Real.log X₀ + 1 with hT₀
  set Br₀ : ℝ := Real.sqrt (2 * max K' 0 * Mc) / cW with hBr₀
  have hBr₀0 : 0 ≤ Br₀ := by positivity
  set Bl : ℝ := Kw b * max 2 Br₀ with hBl
  set Bs : ℝ := T₀ * Real.log X₀ ^ (κ₁ + U) / cW with hBs
  refine ⟨max Bl Bs, ?_⟩
  classical
  intro A P ω X L hX1 hL hV hΩ1 hΩ2 hR0 hR1 z hz2 hzX
  have hX0 : 0 < X := by linarith
  have hlogpow : 0 ≤ Real.log X ^ (-U) := by
    rcases (Real.log_nonneg hX1.le).eq_or_lt with h | h
    · rw [← h]; exact Real.rpow_nonneg le_rfl _
    · exact (Real.rpow_pos_of_pos h _).le
  have hsyn : (0 : ℝ) ≤ X * sieveW ω z := by
    refine mul_nonneg hX0.le ?_
    unfold sieveW
    apply Finset.prod_nonneg
    intro p hp
    simp only [Finset.mem_filter] at hp
    have := (hΩ1 p hp.2.1).2
    have hA0 : 0 < 1 / A₁ := by positivity
    linarith
  have hfac : 0 ≤ 1 + L * Real.log X ^ (-U) := by
    have : 0 ≤ L * Real.log X ^ (-U) := mul_nonneg (by linarith) hlogpow
    linarith
  by_cases hX : X₀ ≤ X
  · -- large X
    obtain ⟨hlog1, hy2, hyX, hyz, hyY⟩ := hX₀ X hX
    have hR1' := (hR1 U' hU'1).2
    have hK0 : 0 ≤ K' := by
      have hsum : 0 ≤ ∑ d ∈ (Finset.range ⌈X ^ α * Real.log X ^ (-C₀')⌉₊).filter
          (fun d : ℕ => (d : ℝ) < X ^ α * Real.log X ^ (-C₀') ∧ Squarefree d ∧ SupportedOn P d),
          |sieveRem A ω X d| := Finset.sum_nonneg fun d _ => abs_nonneg _
      have h2 := hsum.trans hR1'
      have hLX0 : 0 < Real.log X := by linarith
      have hp : 0 < Real.log X ^ (κ + U') := Real.rpow_pos_of_pos hLX0 _
      by_contra hneg
      push_neg at hneg
      have : K' * X / Real.log X ^ (κ + U') < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hX0) hp
      linarith
    have h := large_case A P ω X L κ α A₁ A₀' U C₀' K' Y (Kw b) κ₁ cW Mc m b
      (X ^ α * Real.log X ^ (-C₀') / 2) U' hA₁ hlog1 hX1 hL hκ hΩ1 hV hR0 hR1' hU'2 hm9 hA₀' hMc hMc0 hcW hκ₁ hY1
      ((hW ω hΩ1 hΩ2).1 b) (hW ω hΩ1 hΩ2).2 (hRk ω hΩ1 hΩ2) rfl hy2 hyX hyz hyY hbb hα hα1 hK0 z hz2 hzX
    have hmax : max K' 0 = K' := max_eq_left hK0
    rw [hmax] at hBr₀
    refine h.trans ?_
    have hBlB : Kw b * max 2 (Real.sqrt (2 * K' * Mc) / cW) ≤ max Bl Bs := by
      have : Kw b * max 2 (Real.sqrt (2 * K' * Mc) / cW) = Bl := by rw [hBl, hBr₀]
      rw [this]; exact le_max_left _ _
    have hprod : 0 ≤ X * sieveW ω z * (1 + L * Real.log X ^ (-U)) := mul_nonneg hsyn hfac
    calc Kw b * max 2 (Real.sqrt (2 * K' * Mc) / cW) * (X * sieveW ω z) * (1 + L * Real.log X ^ (-U))
        = Kw b * max 2 (Real.sqrt (2 * K' * Mc) / cW) * (X * sieveW ω z * (1 + L * Real.log X ^ (-U))) := by ring
      _ ≤ max Bl Bs * (X * sieveW ω z * (1 + L * Real.log X ^ (-U))) :=
          mul_le_mul_of_nonneg_right hBlB hprod
      _ = max Bl Bs * (X * sieveW ω z) * (1 + L * Real.log X ^ (-U)) := by ring
  · -- small X
    push_neg at hX
    exact (small_case A P ω X L A₀' A₁ κ₁ cW U X₀ z hA₁ hX1 hL hΩ1 hR0 (hW ω hΩ1 hΩ2).2 hcW hκ₁ hU hlogX₀ hX₀0 hX hz2 hzX).trans
      (by
        have hBsB : Bs ≤ max Bl Bs := le_max_right _ _
        have hprod : 0 ≤ X * sieveW ω z * (1 + L * Real.log X ^ (-U)) := mul_nonneg hsyn hfac
        calc _ = Bs * (X * sieveW ω z * (1 + L * Real.log X ^ (-U))) := by rw [hBs]; ring
          _ ≤ max Bl Bs * (X * sieveW ω z * (1 + L * Real.log X ^ (-U))) :=
              mul_le_mul_of_nonneg_right hBsB hprod
          _ = _ := by ring)
