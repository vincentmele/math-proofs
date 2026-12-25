import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort

set_option autoImplicit false

/-!
# Definitions for the proof of `CarmichaelShort.short_intervals` (Theorem 1.1)

The constants and parameter functions of the assembly (Section 4), the numerical-facts structure `NF`,
the Fourier-side objects `Fth`, `Gint`, `Sexp`, and the hypothesis Props (verbatim statements of other
mission items) used by the final assembly.
-/

namespace CarmichaelShort.T11

/-- Constants of the proof (those produced by the hypothesis Props, and `ε₀`). -/
structure Par where
  ε0 : ℝ
  A0 : ℝ
  C1 : ℝ
  U0 : ℝ
  C4 : ℝ
  M0 : ℝ
  X0 : ℝ
  X1 : ℝ

/-- The factor `F(ϑ, ω)` of Section 4.5, as a function of a Dirichlet character `ϑ` modulo `L'`. -/
noncomputable def Fth {L' : ℕ} (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (ϑ : DirichletCharacter ℂ L') (ω : ℝ) : ℂ :=
  (∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))))) *
    ∏ j, (1 + ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2

/-- The integrand of (4.6). -/
noncomputable def Gint {L' : ℕ} (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ) (Φ : ℝ → ℝ)
    (ϑ : DirichletCharacter ℂ L') (ω : ℝ) : ℂ :=
  (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * (ℓ + h / 2))) * Fth P' qs ρ ϑ ω

/-- The expectation `S = 𝔼[1[n ≡ 1 (L')] Ψ(log n - ℓ)]`, as a finite weighted sum over the pairs `(B, I)`. -/
noncomputable def Sexp (L' : ℕ) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
    ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k *
      (if ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ZMod L') = 1 then
        Ψ (Real.log ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ℝ) - ℓ) else 0)

/-! The explicit parameters, functions of `ℓ = log x`. -/

/-- `X = ℓ² (log ℓ)^(2A₀+10)`. -/
noncomputable def Xf (p : Par) (ℓ : ℝ) : ℝ := ℓ ^ 2 * (Real.log ℓ) ^ (2 * p.A0 + 10)

/-- `Λ = log X`. -/
noncomputable def Lam (p : Par) (ℓ : ℝ) : ℝ := Real.log (Xf p ℓ)

/-- An upper bound for `K = 3(2+U₀) X / (ε₀² N log X)`, valid when `N ≥ X / (log X)^A₀`. -/
noncomputable def Kup (p : Par) (ℓ : ℝ) : ℝ := 3 * (2 + p.U0) * (Lam p ℓ) ^ (p.A0 - 1) / p.ε0 ^ 2

/-- `k`, with `0.77^k ≤ 1/(10 K ℓ)`. -/
noncomputable def kf (p : Par) (ℓ : ℝ) : ℕ := ⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ + 1

/-- `log D`, where `D ≥ L X^k` and `log L ≤ X^0.29 log X`. -/
noncomputable def lDf (p : Par) (ℓ : ℝ) : ℝ :=
  (Xf p ℓ) ^ (0.29 : ℝ) * Lam p ℓ + (kf p ℓ : ℝ) * Lam p ℓ

noncomputable def Df (p : Par) (ℓ : ℝ) : ℝ := Real.exp (lDf p ℓ)

/-- `h = exp(-(1 - 3 ε₀) ℓ / log X)`. -/
noncomputable def hf (p : Par) (ℓ : ℝ) : ℝ := Real.exp (-((1 - 3 * p.ε0) * ℓ / Lam p ℓ))

/-- `J* = log(10⁶ D ℓ / h)`. -/
noncomputable def Jf (p : Par) (ℓ : ℝ) : ℝ :=
  Real.log (10 ^ 6) + lDf p ℓ + Real.log ℓ + (1 - 3 * p.ε0) * ℓ / Lam p ℓ

/-- `T = 2π² J*² / (3h)`. -/
noncomputable def Tf (p : Par) (ℓ : ℝ) : ℝ := 2 * Real.pi ^ 2 * (Jf p ℓ) ^ 2 / (3 * hf p ℓ)

/-- The numerical facts for large `ℓ`. -/
structure NF (p : Par) (ℓ : ℝ) : Prop where
  l1 : 1 ≤ Real.log ℓ
  hX : 16 ≤ Xf p ℓ ∧ p.X0 ≤ Xf p ℓ ∧ p.X1 ≤ Xf p ℓ
  hLam : 2 * Real.log ℓ ≤ Lam p ℓ ∧ Lam p ℓ ≤ (2 + p.ε0) * Real.log ℓ
  hk : (kf p ℓ : ℝ) ≤ 5 * Real.log ℓ
  hcorr : 10 ^ 4 * p.C1 * (Real.sqrt (Xf p ℓ) * (Lam p ℓ) ^ 2 *
      Real.log (3 * Df p ℓ * (1 + Tf p ℓ))) ≤ p.ε0 ^ 2 * (Xf p ℓ / (Lam p ℓ) ^ p.A0)
  hk2 : 12 * (kf p ℓ : ℝ) * (kf p ℓ : ℝ) * Lam p ℓ ≤ Xf p ℓ
  hD : Xf p ℓ ≤ Df p ℓ
  hM1 : max (kf p ℓ : ℝ) p.M0 ≤ ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2
  hM2 : p.C4 * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2) ^ (-(1 / 8 : ℝ)) ≤ 1 / 10
  hM3 : 8 * Real.pi * Lam p ℓ ≤ ℓ
  hM4 : (ℓ + 1 / 2) * Lam p ℓ ≤ 2 * ℓ * (Lam p ℓ - Real.log 2) ∧ Real.log 2 < Lam p ℓ
  hM5 : 4 * Tf p ℓ * Df p ℓ * ℓ ≤
      Real.exp ((1 - 2 * p.ε0) * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2))
  hb0 : 2 ≤ ℓ / Lam p ℓ - (kf p ℓ : ℝ)
  hfin : (1 / 2 - p.ε0) * ℓ + Real.log (4 * Df p ℓ * ℓ) + (1 - 3 * p.ε0) * ℓ / Lam p ℓ ≤
      (ℓ / Lam p ℓ - (kf p ℓ : ℝ)) * Real.log ℓ
  hint : Real.log 2 + (1 / 2 - 3 * p.ε0) * ℓ / Real.log ℓ ≤ (1 - 3 * p.ε0) * ℓ / Lam p ℓ
  hN1 : 2 * (kf p ℓ : ℝ) * (Lam p ℓ) ^ p.A0 ≤ Xf p ℓ
  hN2 : 16 * ℓ * (Lam p ℓ) ^ (p.A0 - 1) ≤ p.ε0 * Xf p ℓ
  hN3 : 4 * ℓ ^ 2 * (Lam p ℓ) ^ (p.A0 - 1) ≤ Xf p ℓ
  hN4 : 96 * (Lam p ℓ) ^ (p.A0 - 1) ≤ Real.sqrt (Xf p ℓ)
  hN5 : Real.log (200 * ℓ) ≤
      1 / (2 * (384 * Real.pi) ^ 2) * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2) /
        (25 * (2 * (Lam p ℓ) ^ p.A0) ^ 2)
  hN6 : 5 * (kf p ℓ : ℝ) ≤ p.ε0 * (Xf p ℓ / (2 * (Lam p ℓ) ^ p.A0))



/-! ### Hypothesis Props (statements of other items, verbatim) -/

/-- `CarmichaelShort.weight_lemma` (Lemma 4.1). -/
def WeightStatement : Prop :=
  ∀ (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1),
    ∃ Ψ Φ : ℝ → ℝ, Continuous Ψ ∧ (∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) ∧ (∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0) ∧
      Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧ MeasureTheory.Integrable Φ ∧
      -- (a)
      (∀ ω : ℝ, ∫ v : ℝ, (Ψ v : ℂ) * Complex.exp (-(Complex.I * ω * v)) =
          Complex.exp (-(Complex.I * ω * h / 2)) * (Φ ω : ℂ)) ∧
      -- (b)
      (∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) ∧
      -- (c)
      (∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) ∧
      -- (d)
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) ∧
      -- (e)
      (∀ v : ℝ, (Ψ v : ℂ) =
          (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2)))

/-- `CarmichaelShort.spread_lemma` (Lemma 4.2). -/
def SpreadStatement : Prop :=
  ∀ (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : ω ≠ 0) (hω : |ω| ≤ 40),
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2

/-- `CarmichaelShort.local_limit` (Lemma 4.3). -/
def LocalLimitStatement : Prop :=
    ∃ M₀ C₄ : ℝ, 1 ≤ M₀ ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ P' : Finset ℕ, (∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), (∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → max (k : ℝ) M₀ ≤ ρ * P'.card →
    let M : ℝ := ρ * P'.card
    let F₀ : ℝ → ℂ := fun ω =>
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2
    let μ : ℝ := ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j)
    let V : ℝ := ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2
    let ωs : ℝ := 1 / (10 * Real.log X)
    -- (i)
    (1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2) ∧
    -- (ii)
    (∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4))) ∧
    -- (iii), for every Φ with the properties of Lemma 4.1 that the proof uses (see the formalization note)
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℝ → ℝ, Continuous Φ → (∀ ω, Φ (-ω) = Φ ω) →
      (∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) →
      h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C₄ * M ^ (-(1 / 8 : ℝ))) ≤
        ((1 / (2 * Real.pi) : ℝ) *
          ∫ ω in Set.Icc (-ωs) ωs, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * μ)) * F₀ ω).re)

/-- `CarmichaelShort.supply_lichtman` (Lemma 1.6). -/
def SupplyLichtmanStatement : Prop :=
    (∀ θ : ℝ, ABCarmichael.lichtmanExp < θ → SupplyOne θ) ∧
    ∃ A₀ X₁ : ℝ, 1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ)

/-- `CarmichaelShort.korselt_lemma` (Lemma 1.5). -/
def KorseltStatement : Prop :=
  ∀ (n : ℕ), Squarefree n → 1 < n → ¬ n.Prime → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → IsCarmichael n

/-- `CarmichaelShort.t12_induced_primitive` (every modulus). -/
def InducedStatement : Prop :=
  ∀ (Q : ℕ) [NeZero Q],
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1)

open Classical in
/-- `CarmichaelShort.correction_primes` (Lemma 3.2). -/
def CorrStatement : Prop :=
  ABCarmichael.GRHStatement →
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    12 * k * (k + Q₀.card) * Real.log X ≤ X →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k

/-- `ACarmichael.lcm_smooth_bound` (proved, public), as used in the Theorem 1.2 assembly. -/
def LcmStatement : Prop :=
  ∀ (S : Finset ℕ) (u : ℕ → ℕ) (y B : ℝ), 0 ≤ y → 1 ≤ B →
    (∀ s ∈ S, u s ≠ 0 ∧ (u s : ℝ) ≤ B ∧ ∀ q ∈ (u s).primeFactors, (q : ℝ) ≤ y) →
    Real.log (S.lcm u : ℕ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log B


open Classical in
def CorrBody (C₁ U₀ X₀ : ℝ) : Prop :=
  1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    12 * k * (k + Q₀.card) * Real.log X ≤ X →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k

def LLBody (M₀ C₄ : ℝ) : Prop :=
  1 ≤ M₀ ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ P' : Finset ℕ, (∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), (∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → max (k : ℝ) M₀ ≤ ρ * P'.card →
    let M : ℝ := ρ * P'.card
    let F₀ : ℝ → ℂ := fun ω =>
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2
    let μ : ℝ := ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j)
    let V : ℝ := ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2
    let ωs : ℝ := 1 / (10 * Real.log X)
    -- (i)
    (1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2) ∧
    -- (ii)
    (∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4))) ∧
    -- (iii), for every Φ with the properties of Lemma 4.1 that the proof uses (see the formalization note)
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℝ → ℝ, Continuous Φ → (∀ ω, Φ (-ω) = Φ ω) →
      (∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) →
      h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C₄ * M ^ (-(1 / 8 : ℝ))) ≤
        ((1 / (2 * Real.pi) : ℝ) *
          ∫ ω in Set.Icc (-ωs) ωs, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * μ)) * F₀ ω).re)

def SupBody (A₀ X₁ : ℝ) : Prop :=
  1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ)


end CarmichaelShort.T11
