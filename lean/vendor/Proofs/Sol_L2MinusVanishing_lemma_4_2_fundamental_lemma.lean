/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_4_2_fundamental_lemma`, Prove2Me theorem b930f034-1d60-535b-afeb-69df87048dcd
  https://prove2.me/theorems/b930f034-1d60-535b-afeb-69df87048dcd
Submission 168f24d3-3591-4dec-9368-d9fad05282fa by vincentmele,
  submitted 2026-12-27 02:17 UTC, accepted 2026-12-27 02:19 UTC.
Statement by vincentmele, published 2026-12-26 20:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_4_2_fundamental_lemma`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_upper
import Theorems.Thm_L2MinusVanishing_p245e_fl_core

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_4_2_fundamental_lemma (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ C : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X →
        |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤
          C * (X * sieveW ω z) *
            (Real.exp (-α * (Real.log X / Real.log z) *
                (Real.log (Real.log X / Real.log z) -
                  Real.log (Real.log (3 * (Real.log X / Real.log z))) - Real.log (κ / α) - 2)) +
              L * Real.log X ^ (-U)) := by
  obtain ⟨B, hB⟩ := L2MinusVanishing.p245e_fl_upper κ α A₁ A₂ A₀' U C₀ K hκ hα hα1 hA₁ hA₂ hA₀' hU
  obtain ⟨u₀, C₁, hC₁⟩ := L2MinusVanishing.p245e_fl_core κ α A₁ A₂ A₀' U C₀ K hκ hα hα1 hA₁ hA₂ hA₀' hU
  set u₁ : ℝ := max u₀ 1 with hu₁
  have hu₁1 : 1 ≤ u₁ := le_max_right _ _
  set G : ℝ := Real.log u₁ + |Real.log (κ / α)| + 2 with hG
  have hlu₁ : 0 ≤ Real.log u₁ := Real.log_nonneg hu₁1
  have hG0 : 0 ≤ G := by have := abs_nonneg (Real.log (κ / α)); rw [hG]; linarith
  set M : ℝ := α * u₁ * G with hM
  have hM0 : 0 ≤ M := by rw [hM]; have := mul_nonneg hα.le (by linarith : (0 : ℝ) ≤ u₁); positivity
  set B' : ℝ := max B 0 with hB'
  refine ⟨max C₁ ((B' + 1) * Real.exp M), ?_⟩
  intro A P ω X L hX1 hL hV hΩ1 hΩ2 hR0 hR1 z hz2 hzX
  have hX0 : 0 < X := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hLX0 : 0 < Real.log X := Real.log_pos hX1
  set u : ℝ := Real.log X / Real.log z with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ hlz]
    have := Real.log_le_log (by linarith) hzX
    linarith
  -- positivity facts
  have hWnn : 0 ≤ sieveW ω z := by
    unfold sieveW
    apply Finset.prod_nonneg
    intro p hp
    simp only [Finset.mem_filter] at hp
    have := (hΩ1 p hp.2.1).2
    have hA0 : 0 < 1 / A₁ := by positivity
    linarith
  have hP : 0 ≤ X * sieveW ω z := mul_nonneg hX0.le hWnn
  set E := Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set t := L * Real.log X ^ (-U) with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (Real.rpow_nonneg hLX0.le _)
  by_cases hup : u₀ ≤ u
  · have h := hC₁ A P ω X L hX1 hL hV hΩ1 hΩ2 hR0 hR1 z hz2 hzX hup
    refine h.trans ?_
    have : C₁ ≤ max C₁ ((B' + 1) * Real.exp M) := le_max_left _ _
    have h2 : 0 ≤ X * sieveW ω z * (E + t) := mul_nonneg hP (by linarith)
    calc C₁ * (X * sieveW ω z) * (E + t) = C₁ * (X * sieveW ω z * (E + t)) := by ring
      _ ≤ max C₁ ((B' + 1) * Real.exp M) * (X * sieveW ω z * (E + t)) :=
          mul_le_mul_of_nonneg_right this h2
      _ = _ := by ring
  · push_neg at hup
    have hS := hB A P ω X L hX1 hL hV hΩ1 hΩ2 hR0 hR1 z hz2 hzX
    have hSnn : (0 : ℝ) ≤ (siftedCount A P z : ℝ) := Nat.cast_nonneg _
    have habs : |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤ (siftedCount A P z : ℝ) + X * sieveW ω z := by
      rw [abs_le]; constructor <;> linarith
    have hBB : B ≤ B' := le_max_left _ _
    have hB0 : 0 ≤ B' := le_max_right _ _
    -- E lower bound
    have hlogu : Real.log u ≤ Real.log u₁ := Real.log_le_log (by linarith) (hup.le.trans (le_max_left _ _))
    have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have hl3u : 1 ≤ Real.log (3 * u) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith
    have hll : 0 ≤ Real.log (Real.log (3 * u)) := Real.log_nonneg hl3u
    have hg : Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2 ≤ G := by
      have := le_abs_self (Real.log (κ / α))
      have := neg_abs_le (Real.log (κ / α))
      rw [hG]; linarith
    have hαu : 0 ≤ α * u := by positivity
    have hEM : 1 ≤ Real.exp M * E := by
      rw [hE, ← Real.exp_add]
      apply Real.one_le_exp
      have h1 : α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2) ≤ α * u * G :=
        mul_le_mul_of_nonneg_left hg hαu
      have h2 : α * u * G ≤ α * u₁ * G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hup.le.trans (le_max_left _ _)) hα.le) hG0
      have e : -α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2) =
          -(α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) := by ring
      rw [e, hM]
      linarith
    have hexpM : 1 ≤ Real.exp M := Real.one_le_exp hM0
    have h1t : 1 + t ≤ Real.exp M * (E + t) := by
      have h5 : 1 * t ≤ Real.exp M * t := mul_le_mul_of_nonneg_right hexpM ht0
      have e : Real.exp M * (E + t) = Real.exp M * E + Real.exp M * t := by ring
      rw [e]; linarith
    calc |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤ (siftedCount A P z : ℝ) + X * sieveW ω z := habs
      _ ≤ B * (X * sieveW ω z) * (1 + t) + X * sieveW ω z := by linarith
      _ ≤ (B' + 1) * (X * sieveW ω z) * (1 + t) := by
          have h1 : B * (X * sieveW ω z) * (1 + t) ≤ B' * (X * sieveW ω z) * (1 + t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB hP) (by linarith)
          have h2 : X * sieveW ω z ≤ X * sieveW ω z * (1 + t) := by
            have := mul_nonneg hP ht0
            have e : X * sieveW ω z * (1 + t) = X * sieveW ω z + X * sieveW ω z * t := by ring
            rw [e]; linarith
          have e : (B' + 1) * (X * sieveW ω z) * (1 + t) =
              B' * (X * sieveW ω z) * (1 + t) + X * sieveW ω z * (1 + t) := by ring
          rw [e]; linarith
      _ ≤ (B' + 1) * (X * sieveW ω z) * (Real.exp M * (E + t)) :=
          mul_le_mul_of_nonneg_left h1t (mul_nonneg (by linarith) hP)
      _ = (B' + 1) * Real.exp M * (X * sieveW ω z) * (E + t) := by ring
      _ ≤ max C₁ ((B' + 1) * Real.exp M) * (X * sieveW ω z) * (E + t) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hP
