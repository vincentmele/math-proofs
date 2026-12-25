import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_least_in_class
import Theorems.Thm_CarmichaelShort_supply_lichtman
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- `CarmichaelShort.least_in_class` (Theorem 1.2, Proved). -/
def LeastInClassStatement : Prop :=
  ∀ (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hS : SupplyOne θ) (τ : ℝ) (hτ : 2 < τ) (hτθ : τ < 1 / θ) (ε : ℝ) (hε : 0 < ε),
       ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε)

/-- `CarmichaelShort.supply_lichtman` (Lemma 1.6). -/
def SupplyLichtmanStatement : Prop :=
  (∀ θ : ℝ, ABCarmichael.lichtmanExp < θ → SupplyOne θ) ∧
    ∃ A₀ X₁ : ℝ, 1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ)
theorem lichtman_pos : 0 < ABCarmichael.lichtmanExp := by
  unfold ABCarmichael.lichtmanExp
  have : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  positivity

theorem lichtman_lt : ABCarmichael.lichtmanExp < 1 / (3.5165 : ℝ) := by
  unfold ABCarmichael.lichtmanExp
  have hs : (1.648359375 : ℝ) < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have hs0 : 0 < Real.sqrt (Real.exp 1) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem cor_B1 (hT : LeastInClassStatement) (hL : SupplyLichtmanStatement) (hGRH : ABCarmichael.GRHStatement) :
    (∀ τ : ℝ, 2 < τ → τ < 1 / ABCarmichael.lichtmanExp → ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
        a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧
          (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε)) ∧
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∀ p ∈ m.primeFactors, Real.log m ^ (3.52 : ℝ) < p) →
      ∀ a : ℤ, Int.gcd a m = 1 →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (4.64 : ℝ) := by
  have hpos := lichtman_pos
  have part1 : ∀ τ : ℝ, 2 < τ → τ < 1 / ABCarmichael.lichtmanExp → ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
        a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧
          (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε) := by
    intro τ hτ hτL ε hε
    have hτ0 : 0 < τ := by linarith
    have h1 : ABCarmichael.lichtmanExp < 1 / τ := by
      rw [lt_div_iff₀ hτ0]
      rw [lt_div_iff₀ hpos] at hτL
      linarith
    have h2 : 1 / τ < 1 / 2 := by
      rw [div_lt_div_iff₀ hτ0 (by norm_num)]; linarith
    have h1' : 0 < 1 / τ := by positivity
    set θ : ℝ := (ABCarmichael.lichtmanExp + 1 / τ) / 2 with hθdef
    have hθL : ABCarmichael.lichtmanExp < θ := by rw [hθdef]; linarith
    have hθ1 : θ < 1 / τ := by rw [hθdef]; linarith
    have hθ0 : 0 < θ := by linarith
    have hθ' : θ < 1 / 2 := by linarith
    have hτθ : τ < 1 / θ := by
      rw [lt_div_iff₀ hθ0]
      rw [lt_div_iff₀ hτ0] at hθ1
      linarith
    exact hT hGRH θ hθ0 hθ' (hL.1 θ hθL) τ hτ hτθ ε hε
  refine ⟨part1, ?_⟩
  have hτL : (3.5165 : ℝ) < 1 / ABCarmichael.lichtmanExp := by
    rw [lt_div_iff₀ hpos]
    have := lichtman_lt
    rw [lt_div_iff₀ (by norm_num)] at this
    linarith
  obtain ⟨m₀, hm₀⟩ := part1 3.5165 (by norm_num) hτL 0.002 (by norm_num)
  refine ⟨max m₀ 16, fun m hm hpf a ha => ?_⟩
  have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm16 : (16 : ℕ) ≤ m := le_trans (le_max_right _ _) hm
  have hm16' : (16 : ℝ) ≤ m := by exact_mod_cast hm16
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hlog : 1 < Real.log m := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hsm : smoothPart m (Real.log m ^ (3.5165 : ℝ)) = 1 := by
    unfold smoothPart
    have : m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.log m ^ (3.5165 : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hle
      have h1 := hpf p hp
      have h2 : Real.log m ^ (3.5165 : ℝ) ≤ Real.log m ^ (3.52 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
      linarith
    rw [this, Finset.prod_empty]
  have hmod : a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ (3.5165 : ℝ)) : ℤ)] := by
    rw [hsm]; exact Int.modEq_one
  obtain ⟨n, h1, h2, h3⟩ := hm₀ m hm0 a ha hmod
  refine ⟨n, h1, h2, le_trans h3 ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le hm1
  norm_num

theorem solution_local (hT : LeastInClassStatement) (hL : SupplyLichtmanStatement) (hGRH : ABCarmichael.GRHStatement) :
    (∀ τ : ℝ, 2 < τ → τ < 1 / ABCarmichael.lichtmanExp → ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
        a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧
          (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε)) ∧
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∀ p ∈ m.primeFactors, Real.log m ^ (3.52 : ℝ) < p) →
      ∀ a : ℤ, Int.gcd a m = 1 →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (4.64 : ℝ) :=
  cor_B1 hT hL hGRH


theorem solution (hGRH : ABCarmichael.GRHStatement) :
    (∀ τ : ℝ, 2 < τ → τ < 1 / ABCarmichael.lichtmanExp → ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
        a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧
          (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε)) ∧
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∀ p ∈ m.primeFactors, Real.log m ^ (3.52 : ℝ) < p) →
      ∀ a : ℤ, Int.gcd a m = 1 →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (4.64 : ℝ) := by
  exact cor_B1 (by intro hGRH θ hθ hθ' hS τ hτ hτθ ε hε; exact CarmichaelShort.least_in_class hGRH θ hθ hθ' hS τ hτ hτθ ε hε) CarmichaelShort.supply_lichtman hGRH
