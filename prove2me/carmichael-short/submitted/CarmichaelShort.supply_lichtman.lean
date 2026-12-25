import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_ABCarmichael_lichtman_theorem_1_1
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



def LichtmanStatement : Prop :=
  ∀ (a : ℤ), 0 < a → ∀ β : ℝ, ABCarmichael.lichtmanExp < β →
    ∃ C c₀ x₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₀ * x / (Real.log x) ^ C ≤
        ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ)

theorem lichtmanExp_pos : 0 < ABCarmichael.lichtmanExp := by
  unfold ABCarmichael.lichtmanExp
  positivity

theorem lichtmanExp_lt : ABCarmichael.lichtmanExp < (0.29 : ℝ) := by
  unfold ABCarmichael.lichtmanExp
  have he := Real.exp_one_gt_d9
  have hs : (1.6164 : ℝ) < Real.sqrt (Real.exp 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hpos : (0:ℝ) < 32 * Real.sqrt (Real.exp 1) := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- the Lichtman set for `X/2 < p ≤ X` -/
theorem core (hL : LichtmanStatement) (β : ℝ) (hβ : ABCarmichael.lichtmanExp < β) (hβ0 : 0 ≤ β) :
    ∃ C c₀ x₁ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ ∀ X : ℝ, x₁ ≤ X →
      c₀ * (X / 2) / (Real.log (X / 2)) ^ C ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ β}.ncard : ℝ) := by
  obtain ⟨C, c₀, x₀, hC, hc, H⟩ := hL 1 one_pos β hβ
  refine ⟨C, c₀, max (2 * x₀) 1, hC, hc, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : 2 * x₀ ≤ X := le_trans (le_max_left _ _) hX
  have hx : x₀ ≤ X / 2 := by linarith
  have h := H (X / 2) hx
  refine h.trans ?_
  have hfin : {p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ β}.Finite := by
    apply (Set.finite_le_nat ⌊X⌋₊).subset
    intro p hp
    exact Nat.le_floor hp.2.2.1
  have hsub : {p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ 2 * (X / 2) ∧
          ∀ q ∈ ((p : ℤ) - 1).natAbs.primeFactors, (q : ℝ) ≤ (X / 2) ^ β} ⊆
      {p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ β} := by
    intro p ⟨hp, h1, h2, h3⟩
    have hp1 : 1 ≤ p := hp.one_lt.le
    have habs : ((p : ℤ) - 1).natAbs = p - 1 := by omega
    rw [habs] at h3
    refine ⟨hp, h1, by linarith, ?_⟩
    intro q hq
    refine (h3 q hq).trans ?_
    exact Real.rpow_le_rpow (by linarith) (by linarith) hβ0
  exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem supply_lichtman_of (hL : LichtmanStatement) :
    (∀ θ : ℝ, ABCarmichael.lichtmanExp < θ → SupplyOne θ) ∧
    ∃ A₀ X₁ : ℝ, 1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ) := by
  constructor
  · intro θ hθ ε hε
    obtain ⟨C, c₀, x₁, hC, hc, H⟩ := core hL θ hθ (lichtmanExp_pos.le.trans hθ.le)
    have hlo := (isLittleO_log_rpow_rpow_atTop C hε).bound (half_pos hc)
    have hlo' := (Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually hlo
    filter_upwards [hlo', Filter.eventually_ge_atTop (max x₁ 3)] with X hX hX'
    have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX'
    have hx1 : x₁ ≤ X := le_trans (le_max_left _ _) hX'
    have hy : 1 < X / 2 := by linarith
    have hlog : 0 < Real.log (X / 2) := Real.log_pos hy
    have hpow : 0 < Real.log (X / 2) ^ C := Real.rpow_pos_of_pos hlog C
    have hy0 : 0 < X / 2 := by linarith
    simp only [id] at hX
    rw [Real.norm_of_nonneg hpow.le, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le ε)] at hX
    have h2 : X ^ (1 - ε) ≤ 2 * (X / 2) ^ (1 - ε) := by
      have : X = 2 * (X / 2) := by ring
      calc X ^ (1 - ε) = (2 * (X / 2)) ^ (1 - ε) := by rw [← this]
        _ = 2 ^ (1 - ε) * (X / 2) ^ (1 - ε) := Real.mul_rpow (by norm_num) hy0.le
        _ ≤ 2 * (X / 2) ^ (1 - ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy0.le _)
          calc (2:ℝ) ^ (1 - ε) ≤ 2 ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
    have h3 : 2 * (X / 2) ^ (1 - ε) ≤ c₀ * (X / 2) / Real.log (X / 2) ^ C := by
      rw [le_div_iff₀ hpow]
      have hsplit : (X / 2) ^ (1 - ε) * (X / 2) ^ ε = X / 2 := by
        rw [← Real.rpow_add hy0]; simp
      calc 2 * (X / 2) ^ (1 - ε) * Real.log (X / 2) ^ C
          ≤ 2 * (X / 2) ^ (1 - ε) * (c₀ / 2 * (X / 2) ^ ε) := by
            apply mul_le_mul_of_nonneg_left hX
            exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy0.le _)
        _ = c₀ * ((X / 2) ^ (1 - ε) * (X / 2) ^ ε) := by ring
        _ = c₀ * (X / 2) := by rw [hsplit]
    have h4 := H X hx1
    have hfin : {p : ℕ | p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ}.Finite := by
      apply (Set.finite_le_nat ⌊X⌋₊).subset
      intro p hp
      exact Nat.le_floor hp.2.2.1
    have hsub : {p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ} ⊆
        {p : ℕ | p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ} := by
      intro p ⟨hp, h1, h2, h3⟩
      exact ⟨hp, by linarith, h2, h3⟩
    have h6 : ((({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ}.ncard : ℕ)) : ℝ) ≤
        (CarmichaelShort.supplyOneCount θ X : ℝ) := by
      unfold CarmichaelShort.supplyOneCount
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    exact h2.trans (h3.trans (h4.trans h6))
  · obtain ⟨C, c₀, x₁, hC, hc, H⟩ :=
      core hL (0.29 : ℝ) lichtmanExp_lt (by norm_num)
    refine ⟨C + 1, max (max x₁ 3) (Real.exp (2 / c₀)), by linarith, ?_⟩
    intro X hX
    have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hx1 : x₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hXe : Real.exp (2 / c₀) ≤ X := le_trans (le_max_right _ _) hX
    have hL2 : 2 / c₀ ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact hXe
    have hy : 1 < X / 2 := by linarith
    have hl : 0 < Real.log (X / 2) := Real.log_pos hy
    have hlL : Real.log (X / 2) ≤ Real.log X :=
      Real.log_le_log (by linarith) (by linarith)
    have hL0 : 0 < Real.log X := lt_of_lt_of_le hl hlL
    have hpl : 0 < Real.log (X / 2) ^ C := Real.rpow_pos_of_pos hl C
    have hpL : 0 < Real.log X ^ C := Real.rpow_pos_of_pos hL0 C
    have hple : Real.log (X / 2) ^ C ≤ Real.log X ^ C :=
      Real.rpow_le_rpow hl.le hlL (by linarith)
    have hadd : Real.log X ^ (C + 1) = Real.log X ^ C * Real.log X := by
      rw [Real.rpow_add hL0, Real.rpow_one]
    have hcL : 2 ≤ c₀ * Real.log X := by
      have := mul_le_mul_of_nonneg_left hL2 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    refine le_trans ?_ (H X hx1)
    calc X / Real.log X ^ (C + 1) = X / (Real.log X ^ C * Real.log X) := by rw [hadd]
      _ ≤ c₀ * (X / 2) / Real.log X ^ C := by
          rw [div_le_div_iff₀ (by positivity) hpL]
          have hX0 : 0 ≤ X := by linarith
          nlinarith [mul_nonneg hX0 hpL.le]
      _ ≤ c₀ * (X / 2) / Real.log (X / 2) ^ C := by
          apply div_le_div_of_nonneg_left (by positivity) hpl hple

theorem solution :
    (∀ θ : ℝ, ABCarmichael.lichtmanExp < θ → SupplyOne θ) ∧
    ∃ A₀ X₁ : ℝ, 1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ) :=
  supply_lichtman_of (fun a ha β hβ => ABCarmichael.lichtman_theorem_1_1 a ha β hβ)
