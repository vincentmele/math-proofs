/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_engine`, Prove2Me theorem 926fc651-de21-5eba-9ae5-efce3abe2f28
  https://prove2.me/theorems/926fc651-de21-5eba-9ae5-efce3abe2f28
Submission ceaec2ff-edf0-4089-8372-7e1aab532095 by vincentmele,
  submitted 2026-12-25 00:54 UTC, accepted 2026-12-25 00:55 UTC.
Statement by vincentmele, published 2026-12-25 00:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_engine`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_weighted_correction_primes
import Theorems.Thm_ABCarmichaelOmega_exact_size_fourier
import Theorems.Thm_ABCarmichael_few_exceptional
import Theorems.Thm_ABCarmichaelOmega_p212e_pool
import Theorems.Thm_ABCarmichaelOmega_p212e_sums
open ABCarmichael

namespace ABCarmichaelOmega

/-- A smaller constant also satisfies the size hypothesis. -/
private theorem p212e_engine_mono {C C₁ X D : ℝ} {k₀ : ℕ} {N : ℝ} (hC : C ≤ C₁) (hX : 3 ≤ X) (hD : X ≤ D)
    (hk₀ : 1 ≤ k₀)
    (h : 10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * N) :
    10 ^ 4 * C * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * N := by
  have hk : (1 : ℝ) ≤ k₀ := Nat.one_le_cast.mpr hk₀
  have hlog : 0 ≤ Real.log (3 * D * k₀) := by
    apply Real.log_nonneg
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - 3) (by linarith : (0 : ℝ) ≤ (k₀ : ℝ) - 1)]
  have hS : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hlog
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS) h
  gcongr

/-- The numerical part: the two error terms and the main term. -/
private theorem p212e_engine_final {φ c u A T1 E prob : ℝ} (hφ : 0 < φ) (hc : 0 < c) (hu : u = 1 / (40 * c))
    (hA : A = 3 / (20 * c)) (hT1 : T1 ≤ u) (hE : E ≤ u)
    (h : φ⁻¹ * (A - T1 - E) ≤ prob) : 1 / (10 * φ * c) ≤ prob := by
  have hc' : c ≠ 0 := hc.ne'
  have hφ' : φ ≠ 0 := hφ.ne'
  have key : 1 / (10 * φ * c) = φ⁻¹ * (A - u - u) := by
    subst hu hA
    first
      | (field_simp; ring)
      | field_simp
  rw [key]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hφ.le)) h
  linarith

private theorem p212e_engine_main (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ (∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ n' m : ℕ, 1 ≤ m → 4 * m ≤ n' → n' ≤ P.card →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) →
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ)))) ≤ 1 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
          subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2)) := by
  obtain ⟨C1w, X0w, hC1w, Hw⟩ := weighted_correction_primes hGRH
  obtain ⟨C1f, X0f, hC1f, Hf⟩ := ABCarmichael.few_exceptional hGRH
  refine ⟨max (max C1w C1f) 1, max (max X0w X0f) 3, le_max_right _ _, ?_⟩
  intro X hX k₀ hk₀ A hA hAu P hP D hD h41 k hk h18 rel hsym hdeg n' m hm h4m hn'P hK hexp
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXw : X0w ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXf : X0f ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have h41w := p212e_engine_mono (le_trans (le_max_left _ _) (le_max_left _ _) :
    C1w ≤ max (max C1w C1f) 1) hX3 hD hk₀ h41
  have h41f := p212e_engine_mono (le_trans (le_max_right _ _) (le_max_left _ _) :
    C1f ≤ max (max C1w C1f) 1) hX3 hD hk₀ h41
  -- the density rho
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) / n' := ⟨_, rfl⟩
  rw [← hρdef] at hK hexp ⊢
  have hn'pos : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h4m' : 4 * (m : ℝ) ≤ n' := by exact_mod_cast h4m
  have hρ0 : 0 < ρ := by rw [hρdef]; exact div_pos (by linarith) hn'pos
  have hρ4 : ρ ≤ 1 / 4 := by
    rw [hρdef, div_le_iff₀ hn'pos]; linarith
  have hn'ne : (n' : ℝ) ≠ 0 := hn'pos.ne'
  have hρn : ρ * n' = m := by rw [hρdef]; field_simp
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hpool := fun x => p212e_pool P hPne ρ hρ0 (by linarith) x
  obtain ⟨qs, hinj, hadm, hrel, hwt⟩ := Hw X hXw k₀ hk₀ A hA hAu P hP D (1 / 3) hD (by norm_num)
    le_rfl h41w k hk h18 rel hsym hdeg (poolWeight P ρ)
    (fun x _ => ⟨(hpool x).1, fun θ _ => (hpool x).2.1 θ⟩)
  refine ⟨qs, hinj, hadm, hrel, ?_⟩
  intro L' hL' hL'D P' hP'P hP'card hqP' hcopP' hcopq hcop g hg
  have hsd : (P \ P').card = P.card - n' := by
    rw [Finset.card_sdiff_of_subset hP'P, hP'card]
  have hfe := exact_size_fourier P P' hPne (fun p hp => (hP p hp).1.1) hP'P qs
    (fun j => (hadm j).1.1) hinj hqP' L' hL' hcopP' hcopq D hL'D (1 / 3)
    (by norm_num) m hm (by omega) ρ (by rw [hρdef, hP'card]) (by linarith) g hg
  rw [hsd, hP'card] at hfe
  -- the sums
  have hKbound := Hf X hXf k₀ hk₀ A hA hAu P hP D (1 / 3) hD (by norm_num) le_rfl h41f
  have hNn : (n' : ℝ) ≤ P.card := by exact_mod_cast hn'P
  have hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ Real.sqrt (Real.pi / (6 * m)) := by
    apply Real.sqrt_le_sqrt
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) ?_
    have h1 : ρ * (3 / 4) * n' ≤ ρ * (1 - ρ) * P.card :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hρ0.le) hNn hn'pos.le
        (mul_nonneg hρ0.le (by linarith))
    linarith
  obtain ⟨hs1, hs2⟩ := p212e_sums (k := k) P hPne D k₀ L' hcop ρ hρ0 (by linarith) qs
    (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) _ hKbound hB
  have hc1 : 0 ≤ 3 / 2 * (0.71 : ℝ) ^ k := by positivity
  have hT1' := hs1.trans (hwt.trans (mul_le_mul_of_nonneg_left hs2 hc1))
  have hE : 0 ≤ ((1 - 2 * ρ) ^ (P.card - n'))⁻¹ := by
    apply inv_nonneg.mpr
    apply pow_nonneg
    linarith
  have hT1 := le_trans (mul_le_mul_of_nonneg_left hT1' hE) (le_of_eq_of_le (by ring) hK)
  -- the exponential term
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hc : (0 : ℝ) < ((k : ℝ) + 1) * Real.sqrt m := mul_pos (by positivity) hsm
  have hφL : (Nat.totient L' : ℝ) ≤ L' := by exact_mod_cast Nat.totient_le L'
  have hφD : (Nat.totient L' : ℝ) ≤ D := le_trans hφL hL'D
  have hexp0 := Real.exp_pos
    (-(ρ * (1 - ρ) * ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ))))
  have hE2 : (Nat.totient L' : ℝ) * Real.exp
      (-(ρ * (1 - ρ) * ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ)))) ≤
      1 / (40 * (((k : ℝ) + 1) * Real.sqrt m)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 40) hc)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφD hexp0.le)
      (mul_pos (by norm_num : (0 : ℝ) < 40) hc).le
    linarith
  have hφ : (0 : ℝ) < (Nat.totient L' : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hL'
  have hfin := p212e_engine_final hφ hc rfl (by ring) (le_of_le_of_eq hT1 (by ring)) hE2 hfe
  rw [show (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m)
    = 10 * (Nat.totient L' : ℝ) * (((k : ℝ) + 1) * Real.sqrt m) by ring]
  exact hfin

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_engine (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ (∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ n' m : ℕ, 1 ≤ m → 4 * m ≤ n' → n' ≤ P.card →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) →
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ)))) ≤ 1 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
          subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2)) :=
  p212e_engine_main hGRH
