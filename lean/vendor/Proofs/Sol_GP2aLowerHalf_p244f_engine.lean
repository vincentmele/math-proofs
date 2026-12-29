/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_engine`, Prove2Me theorem 5a53b3d8-d80a-56e5-a68e-60364d8e367d
  https://prove2.me/theorems/5a53b3d8-d80a-56e5-a68e-60364d8e367d
Submission 01f4d2b4-b248-4781-b59f-8b23d82cef30 by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:36 UTC.
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_engine`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_correction_primes_avoiding
import Theorems.Thm_ABCarmichael_few_exceptional
import Theorems.Thm_ABCarmichaelOmega_p212e_pool
import Theorems.Thm_GP2aLowerHalf_exact_size_fourier_cauchy
import Theorems.Thm_GP2aLowerHalf_p244d_sums

namespace GP2aLowerHalf

open ABCarmichael ABCarmichaelOmega

/-- A smaller constant also satisfies the size hypothesis (`k₀ = 1`). -/
private theorem p244f_engine_mono {C C₁ X D η : ℝ} {N : ℝ} (hC : C ≤ C₁) (hX : 3 ≤ X) (hD : X ≤ D)
    (h : 10 ^ 4 * C₁ * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * N) :
    10 ^ 4 * C * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * N := by
  have hlog : 0 ≤ Real.log (3 * D) := Real.log_nonneg (by linarith)
  have hS : 0 ≤ Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hlog
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS) h
  gcongr

/-- The numerical part: the two error terms and the main term. -/
private theorem p244f_engine_final {φ c u A T1 E prob : ℝ} (hφ : 0 < φ) (hc : 0 < c) (hu : u = 1 / (40 * c))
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

private theorem p244f_engine_main (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) → 61 * (κ : ℝ) * (F.card : ℝ) * Real.log X ≤ X →
    ∀ n' m : ℕ, 1 ≤ m → m < n' → n' ≤ P.card →
    (m : ℝ) / n' ≤ η → (m : ℝ) / n' ≤ 1 / 4 →
    η * P.card + ((P.card - n' : ℕ) : ℝ) ≤ 3 * η * n' →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * (15 * X / (η ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) →
    40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
      ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n'))) ≤ 1 →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m) ≤
          ABCarmichaelOmega.subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + κ / 2) := by
  obtain ⟨C1w, X0w, hC1w, Hw⟩ := correction_primes_avoiding hGRH
  obtain ⟨C1f, X0f, hC1f, Hf⟩ := ABCarmichael.few_exceptional hGRH
  refine ⟨max (max C1w C1f) 1, max (max X0w X0f) 3, le_max_right _ _, ?_⟩
  intro X hX P hP D η hD hη0 hη3 hhyp κ hκ h18 F hFp hF61 n' m hm hmn hn'P hρη hρ4 hsum hT1 hT2
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXw : X0w ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXf : X0f ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have h41w := p244f_engine_mono (le_trans (le_max_left _ _) (le_max_left _ _) :
    C1w ≤ max (max C1w C1f) 1) hX3 hD hhyp
  have h41f := p244f_engine_mono (le_trans (le_max_right _ _) (le_max_left _ _) :
    C1f ≤ max (max C1w C1f) 1) hX3 hD hhyp
  have h41w' : 10 ^ 4 * C1w * (Nat.totient 1 : ℝ) *
      (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D * ((1 : ℕ) : ℝ))) ≤ η ^ 2 * P.card := by
    simpa using h41w
  have h41f' : 10 ^ 4 * C1f * (Nat.totient 1 : ℝ) *
      (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D * ((1 : ℕ) : ℝ))) ≤ η ^ 2 * P.card := by
    simpa using h41f
  have h18' : 18 * (κ : ℝ) ^ 2 * (Nat.totient 1 : ℝ) * Real.log X ≤ X := by simpa using h18
  have h61' : 61 * (κ : ℝ) * (F.card : ℝ) * (Nat.totient 1 : ℝ) * Real.log X ≤ X := by simpa using hF61
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) / n' := ⟨_, rfl⟩
  rw [← hρdef] at hρη hρ4 hT1 hT2 ⊢
  have hn'pos : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hρ0 : 0 < ρ := by rw [hρdef]; exact div_pos (by linarith) hn'pos
  have hn'ne : (n' : ℝ) ≠ 0 := hn'pos.ne'
  have hρn : ρ * n' = m := by rw [hρdef]; field_simp
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hAu : ∀ t ∈ (Set.univ : Set (ZMod 1)), IsUnit t := fun t _ => isUnit_of_subsingleton t
  have hPa : ∀ p ∈ P, IsAdmissible 1 Set.univ p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X := by
    intro p hp
    refine ⟨⟨(hP p hp).1, ?_, Set.mem_univ _⟩, (hP p hp).2⟩
    intro h
    exact (hP p hp).1.one_lt.ne' (Nat.dvd_one.mp h)
  have hpool := fun x => p212e_pool P hPne ρ hρ0 (by linarith) x
  obtain ⟨qs, hinj, hadm, hrel, hwt⟩ := Hw X hXw 1 le_rfl Set.univ Set.univ_nonempty hAu P hPa D η hD
    hη0 hη3 h41w' κ hκ h18' F hFp h61' (fun _ _ => False) (fun _ _ _ _ _ _ _ _ h => h)
    (fun q _ _ _ => by simp) (poolWeight P ρ)
    (fun x _ => ⟨(hpool x).1, fun θ _ => (hpool x).2.1 θ⟩)
  refine ⟨qs, hinj, fun j => ⟨(hadm j).1.1, (hadm j).2.1, (hadm j).2.2.1, (hadm j).2.2.2⟩, ?_⟩
  intro L' hL' hL'D P' hP'P hP'card hqP' hcopP' hcopq g hg
  have hsd : (P \ P').card = P.card - n' := by
    rw [Finset.card_sdiff_of_subset hP'P, hP'card]
  have hfe := exact_size_fourier_cauchy P P' hPne (fun p hp => (hP p hp).1) hP'P qs
    (fun j => (hadm j).1.1) hinj hqP' L' hL' hcopP' hcopq D hL'D η hη0 m hm (by rw [hP'card]; exact hmn)
    ρ (by rw [hρdef, hP'card]) hη3 hρη hρ4 (by rw [hsd, hP'card]; exact hsum) g hg
  rw [hsd, hP'card] at hfe
  -- the sums
  have hKbound := Hf X hXf 1 le_rfl Set.univ Set.univ_nonempty hAu P hPa D η hD hη0 hη3 h41f'
  have hNn : (n' : ℝ) ≤ P.card := by exact_mod_cast hn'P
  have hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ Real.sqrt (Real.pi / (6 * m)) := by
    apply Real.sqrt_le_sqrt
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) ?_
    have h1 : ρ * (3 / 4) * n' ≤ ρ * (1 - ρ) * P.card :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hρ0.le) hNn hn'pos.le
        (mul_nonneg hρ0.le (by linarith))
    linarith
  obtain ⟨hs1, hs2⟩ := p244d_sums (κ := κ) P hPne D η L' ρ hρ0 (by linarith) qs
    (15 * X / (η ^ 2 * P.card * Real.log X)) _ (by simpa using hKbound) hB
  have hc1 : 0 ≤ 3 / 2 * (0.71 : ℝ) ^ κ := by positivity
  have hT1' := hs1.trans (hwt.trans (mul_le_mul_of_nonneg_left hs2 hc1))
  have hE : 0 ≤ ((1 - 2 * ρ) ^ (P.card - n'))⁻¹ := by
    apply inv_nonneg.mpr
    apply pow_nonneg
    linarith
  have hT1'' := le_trans (mul_le_mul_of_nonneg_left hT1' hE) (le_of_eq_of_le (by ring) hT1)
  -- the error term
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hc : (0 : ℝ) < ((κ : ℝ) + 1) * Real.sqrt m := mul_pos (by positivity) hsm
  have hφL : (Nat.totient L' : ℝ) ≤ L' := by exact_mod_cast Nat.totient_le L'
  have hφD : (Nat.totient L' : ℝ) ≤ D := le_trans hφL hL'D
  have hτ0 : 0 ≤ (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
      Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) :=
    mul_nonneg (zpow_nonneg (by linarith) _) (Real.exp_pos _).le
  set τ₂ := (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
      Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) with hτ₂
  have hE2 : (Nat.totient L' : ℝ) * τ₂ ≤ 1 / (40 * (((κ : ℝ) + 1) * Real.sqrt m)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 40) hc)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφD hτ0)
      (mul_pos (by norm_num : (0 : ℝ) < 40) hc).le
    have h2 : D * τ₂ * (40 * (((κ : ℝ) + 1) * Real.sqrt m)) =
        40 * ((κ : ℝ) + 1) * D * Real.sqrt m * τ₂ := by ring
    linarith
  have hφ : (0 : ℝ) < (Nat.totient L' : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hL'
  have hfin := p244f_engine_final hφ hc rfl (by ring) (le_of_le_of_eq hT1'' (by ring)) hE2 hfe
  rw [show (10 * (Nat.totient L' : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m)
    = 10 * (Nat.totient L' : ℝ) * (((κ : ℝ) + 1) * Real.sqrt m) by ring]
  exact hfin

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_engine (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) → 61 * (κ : ℝ) * (F.card : ℝ) * Real.log X ≤ X →
    ∀ n' m : ℕ, 1 ≤ m → m < n' → n' ≤ P.card →
    (m : ℝ) / n' ≤ η → (m : ℝ) / n' ≤ 1 / 4 →
    η * P.card + ((P.card - n' : ℕ) : ℝ) ≤ 3 * η * n' →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * (15 * X / (η ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) →
    40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
      ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n'))) ≤ 1 →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m) ≤
          ABCarmichaelOmega.subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + κ / 2) :=
  p244f_engine_main hGRH
