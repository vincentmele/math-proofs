import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_least_in_class
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- `CarmichaelShort.least_in_class` (Theorem 1.2, Proved). -/
private def LeastInClassStatement : Prop :=
  ∀ (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hS : SupplyOne θ) (τ : ℝ) (hτ : 2 < τ) (hτθ : τ < 1 / θ) (ε : ℝ) (hε : 0 < ε),
       ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε)

/-- `CarmichaelShort.supply_lichtman` (Lemma 1.6). -/
private def SupplyLichtmanStatement : Prop :=
  (∀ θ : ℝ, ABCarmichael.lichtmanExp < θ → SupplyOne θ) ∧
    ∃ A₀ X₁ : ℝ, 1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ)
private theorem cor_B2 (hT : LeastInClassStatement) (hGRH : ABCarmichael.GRHStatement)
    (hS : ∀ θ : ℝ, 0 < θ → SupplyOne θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 2 < τ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 + ε) := by
  have h8 : 0 < 8 / ε := by positivity
  set τ : ℝ := 2 + 8 / ε with hτdef
  have hτ : 2 < τ := by rw [hτdef]; linarith
  have hτ0 : 0 < τ := by linarith
  have hθ : 0 < 1 / (2 * τ) := by positivity
  have hθ' : 1 / (2 * τ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hτθ : τ < 1 / (1 / (2 * τ)) := by
    rw [one_div_one_div]; linarith
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨m₀, hm₀⟩ := hT hGRH (1 / (2 * τ)) hθ hθ' (hS _ hθ) τ hτ hτθ (ε / 2) hε2
  have hexp : 2 * τ / (τ - 2) + ε / 2 = 2 + ε := by
    have : τ - 2 = 8 / ε := by rw [hτdef]; ring
    rw [this, hτdef]
    field_simp
    ring
  refine ⟨τ, hτ, m₀, fun m hm a ha hmod => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := hm₀ m hm a ha hmod
  exact ⟨n, h1, h2, by rwa [hexp] at h3⟩

private theorem solution_local (hT : LeastInClassStatement) (hGRH : ABCarmichael.GRHStatement)
    (hS : ∀ θ : ℝ, 0 < θ → SupplyOne θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 2 < τ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 + ε) :=
  cor_B2 hT hGRH hS ε hε


theorem _root_.P2MRelease.sol_CarmichaelShort_least_in_class_every_theta (hGRH : ABCarmichael.GRHStatement)
    (hS : ∀ θ : ℝ, 0 < θ → SupplyOne θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 2 < τ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 + ε) := by
  exact cor_B2 (by intro hGRH θ hθ hθ' hS τ hτ hτθ ε hε; exact CarmichaelShort.least_in_class hGRH θ hθ hθ' hS τ hτ hτθ ε hε) hGRH hS ε hε
