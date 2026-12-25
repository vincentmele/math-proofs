import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11
import Theorems.Thm_CarmichaelShort_weight_lemma
import Theorems.Thm_CarmichaelShort_spread_lemma
import Theorems.Thm_CarmichaelShort_local_limit
import Theorems.Thm_CarmichaelShort_supply_lichtman
import Theorems.Thm_CarmichaelShort_korselt_lemma
import Theorems.Thm_CarmichaelShort_t12_induced_primitive
import Theorems.Thm_CarmichaelShort_correction_primes
import Theorems.Thm_CarmichaelShort_t11_fourier_identity
import Theorems.Thm_CarmichaelShort_t11_regions
import Theorems.Thm_CarmichaelShort_t11_kf_spec
import Theorems.Thm_CarmichaelShort_t11_num_facts
import Theorems.Thm_CarmichaelShort_t11_count_step
import Theorems.Thm_ACarmichael_lcm_smooth_bound
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



-- (definitions imported from Definitions.Def_CarmichaelShortT11)

namespace CarmichaelShort.T11

/-! Statements of the helper theorems, taken as hypotheses (local compile only; on the platform they are the
 theorems `t11_*` themselves). -/

def FourierHyp : Prop :=
  ∀ (L' : ℕ) [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ)
    (hP : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime)
    (Ψ Φ : ℝ → ℝ) (hΦi : MeasureTheory.Integrable Φ)
    (he : ∀ v : ℝ, (Ψ v : ℂ) =
      (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))),
    (T11.Sexp L' P' qs ρ ℓ Ψ : ℂ) =
      (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, T11.Gint P' qs ρ ℓ h Φ ϑ ω

def RegionsHyp : Prop :=
  ∀ (L' : ℕ) [NeZero L'] (P P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (X ℓ h ρ T D η J C4 Kc V M : ℝ) (Φ : ℝ → ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (hX : 16 ≤ X) (hℓ : 1 ≤ ℓ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ Nat.Coprime p L')
    (hP : ∀ p ∈ P, 0 < p)
    (hPP : P' ⊆ P) (hcard : P.card ≤ P'.card + k)
    (hqs : ∀ j, (qs j).Prime ∧ Nat.Coprime (qs j) L')
    (hρ0 : 0 < ρ) (hρ : ρ ≤ η / 4) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hΦi : MeasureTheory.Integrable Φ) (hΦc : Continuous Φ) (hΦb : ∀ ω, |Φ ω| ≤ h / 2)
    (hD1 : 1 ≤ D) (hH : (Fintype.card (DirichletCharacter ℂ L') : ℝ) ≤ D)
    (hT0 : 0 < T) (hJ : 4 ≤ J) (heJ : Real.exp J = 10 ^ (6 : ℕ) * D * ℓ / h)
    (hTail : ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤ 10 ^ (3 : ℕ) * (J + 1) ^ (2 : ℕ) * Real.exp (-(2 * J)))
    (hFm : ∀ ϑ, IsPrimCond D (Fm ϑ) ∧ (ϑ ≠ 1 → (Fm ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime L' → ϑ (n : ZMod L') = (Fm ϑ).2 (n : ZMod (Fm ϑ).1))
    (hM : M = ρ * P'.card) (hM0 : 0 < M)
    (hV : 1 / 4 * M * Real.log X ^ (2 : ℕ) ≤ V ∧ V ≤ 2 * M * Real.log X ^ (2 : ℕ))
    (hVℓ : 4 * Real.pi * M * Real.log X ^ (2 : ℕ) ≤ ℓ ^ (2 : ℕ))
    (hLL : h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C4 * M ^ (-(1 / 8 : ℝ))) ≤
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ω in Set.Icc (-(1 / (10 * Real.log X))) (1 / (10 * Real.log X)),
            T11.Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω).re)
    (hC4 : C4 * M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10)
    (hSp : ∀ ω : ℝ, ω ≠ 0 → |ω| ≤ 40 →
        1 / (2 * (384 * Real.pi) ^ (2 : ℕ)) * P'.card * ω ^ (2 : ℕ) / (X / (P'.card * Real.log X)) ^ (2 : ℕ) ≤
          ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ (2 : ℕ))
    (hH2 : Real.log (200 * ℓ) ≤
        1 / (2 * (384 * Real.pi) ^ (2 : ℕ)) * M / (25 * ((X / (P'.card * Real.log X)) * Real.log X) ^ (2 : ℕ)))
    (hCorr : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω in exceptionalSet' P T η (Fm ϑ),
        ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖
          ≤ 9 / 2 * Kc * (0.77 : ℝ) ^ k)
    (hK3 : 9 / 2 * Kc * (0.77 : ℝ) ^ k * ℓ ≤ 1 / 2)
    (h4 : 4 * T * D * ℓ ≤ Real.exp ((1 - 2 * η) * M))
    (hk : 5 * (k : ℝ) ≤ η * P'.card),
    h / (4 * (Fintype.card (DirichletCharacter ℂ L') : ℝ) * ℓ) ≤
      ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, T11.Gint P' qs ρ ℓ h Φ ϑ ω).re

def KfSpecHyp : Prop :=
  ∀ (p : T11.Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ T11.Lam p ℓ),
    9 / 2 * T11.Kup p ℓ * (0.77 : ℝ) ^ T11.kf p ℓ * ℓ ≤ 1 / 2

def NumFactsHyp : Prop :=
  ∀ (p : T11.Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0),
    ∀ᶠ ℓ : ℝ in Filter.atTop, T11.NF p ℓ

def CountStepHyp : Prop :=
  ∀ (hK : T11.KorseltStatement) (L' : ℕ) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hqinj : Function.Injective qs)
    (hP : ∀ p ∈ P', p.Prime ∧ p - 1 ∣ L') (hq : ∀ j, (qs j).Prime ∧ qs j - 1 ∣ L')
    (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j)
    (X ℓ h ρ b0 : ℝ) (Ψ : ℝ → ℝ) (hΨ0 : ∀ v, 0 ≤ Ψ v) (hΨ1 : ∀ v, Ψ v ≤ 1)
    (hΨs : ∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hXp : ∀ p ∈ P', (p : ℝ) ≤ X) (hXq : ∀ j, (qs j : ℝ) ≤ X)
    (hX1 : 1 < X) (hb0 : 2 ≤ b0) (hb0def : b0 = ℓ / Real.log X - k),
    T11.Sexp L' P' qs ρ ℓ Ψ ≤
      ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard : ℝ) *
        ρ ^ b0

end CarmichaelShort.T11


namespace CarmichaelShort.T11

theorem pl_one_le_log (Y : ℝ) (hY : 3 ≤ Y) : 1 ≤ Real.log Y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem pl_pc_le (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE n).card ≤ (Finset.Icc 1 n).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_Icc]
        exact ⟨hp.2.one_lt.le, by omega⟩
    _ = n := by simp


theorem pl_rpow_le (X θ : ℝ) (hX9 : 9 ≤ X) (hθ' : θ < 1 / 2) : X ^ θ ≤ X / 3 := by
  have hX0 : 0 < X := by linarith
  have h1 : X ^ θ ≤ X ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'.le
  rw [← Real.sqrt_eq_rpow] at h1
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hsq2 := Real.sq_sqrt hX0.le
  have hsq3 : 3 ≤ Real.sqrt X := by
    by_contra h
    push_neg at h
    nlinarith
  nlinarith


theorem pl_pool (hL : LcmStatement) (A0 X : ℝ) (hX9 : 9 ≤ X)
    (hN : X / (Real.log X) ^ A0 ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ)) :
    ∃ (P : Finset ℕ) (L : ℕ),
      (∀ p ∈ P, p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ (p - 1) ∣ L) ∧ L ≠ 0 ∧
      (∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ X ^ (0.29 : ℝ)) ∧
      X / (Real.log X) ^ A0 ≤ (P.card : ℝ) ∧ Real.log L ≤ X ^ (0.29 : ℝ) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hfin : {p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.Finite := by
    apply (Finset.range (⌊X⌋₊ + 1)).finite_toSet.subset
    intro p hp
    have : p ≤ ⌊X⌋₊ := Nat.le_floor hp.2.2.1
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = hfin.toFinset := ⟨_, rfl⟩
  have hmem : ∀ p : ℕ, p ∈ P ↔ (p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)) := by
    intro p
    rw [hP, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hcardN : P.card = Set.ncard {p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)} := by
    rw [hP]
    exact (Set.ncard_eq_toFinset_card _ hfin).symm
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = P.lcm (fun p => p - 1) := ⟨_, rfl⟩
  have hprodne : ∏ p ∈ P, (p - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have := ((hmem p).1 hp).1.two_le
    omega
  have hLdvd : L ∣ ∏ p ∈ P, (p - 1) := by
    rw [hLdef]; exact Finset.lcm_dvd_prod P _
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hLdvd
    exact hprodne hLdvd
  have hpf : ∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ X ^ (0.29 : ℝ) := by
    intro q hq hqL
    have h1 : q ∣ ∏ p ∈ P, (p - 1) := hqL.trans hLdvd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime (fun p => p - 1)).1 h1
    have hp1 := ((hmem p).1 hp).1.two_le
    exact ((hmem p).1 hp).2.2.2 q (Nat.mem_primeFactors.2 ⟨hq, hqp, by omega⟩)
  refine ⟨P, L, ?_, hL0, hpf, ?_, ?_⟩
  · intro p hp
    have h := (hmem p).1 hp
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rw [hLdef]; exact Finset.dvd_lcm hp
  · rw [hcardN]; exact hN
  · have hy : (0 : ℝ) ≤ X ^ (0.29 : ℝ) := Real.rpow_nonneg hX0.le _
    have h := hL P (fun p => p - 1) (X ^ (0.29 : ℝ)) X hy (by linarith) (by
      intro p hp
      have hp1 := ((hmem p).1 hp).1.two_le
      refine ⟨by omega, ?_, ((hmem p).1 hp).2.2.2⟩
      calc (((p - 1 : ℕ)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
        _ ≤ X := ((hmem p).1 hp).2.2.1)
    rw [hLdef]
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hpc : (Nat.primeCounting ⌊X ^ (0.29 : ℝ)⌋₊ : ℝ) ≤ X ^ (0.29 : ℝ) :=
      calc (Nat.primeCounting ⌊X ^ (0.29 : ℝ)⌋₊ : ℝ) ≤ (⌊X ^ (0.29 : ℝ)⌋₊ : ℝ) := by
            exact_mod_cast pl_pc_le _
        _ ≤ X ^ (0.29 : ℝ) := Nat.floor_le hy
    exact h.trans (mul_le_mul_of_nonneg_right hpc hlogX)

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem asm_prime_dvd_finlcm {k : ℕ} (f : Fin k → ℕ) (q : ℕ) (hq : q.Prime)
    (h : q ∣ (Finset.univ : Finset (Fin k)).lcm f) : ∃ j, q ∣ f j := by
  have h1 : q ∣ ∏ j, f j := h.trans (Finset.lcm_dvd_prod _ _)
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 h1
  exact ⟨j, hj⟩


theorem asm_M0 {k : ℕ} (qs : Fin k → ℕ) (X : ℝ) (hq1 : ∀ j, 2 ≤ qs j) (hqX : ∀ j, (qs j : ℝ) ≤ X) :
    ∃ M0 : ℕ, M0 ≠ 0 ∧ (∀ j, (qs j - 1) ∣ M0) ∧
      (∀ q : ℕ, q.Prime → q ∣ M0 → ∃ j, q ∣ qs j - 1) ∧ (M0 : ℝ) ≤ X ^ k := by
  have hprod : ∏ j, (qs j - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j _ => by have := hq1 j; omega)
  have hdvd : (Finset.univ : Finset (Fin k)).lcm (fun j => qs j - 1) ∣ ∏ j, (qs j - 1) :=
    Finset.lcm_dvd_prod _ _
  refine ⟨(Finset.univ : Finset (Fin k)).lcm (fun j => qs j - 1), ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [h0] at hdvd
    exact hprod (zero_dvd_iff.1 hdvd)
  · intro j
    exact Finset.dvd_lcm (Finset.mem_univ j)
  · intro q hq h
    exact asm_prime_dvd_finlcm _ q hq h
  · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) hdvd
    have hle' : (((Finset.univ : Finset (Fin k)).lcm (fun j => qs j - 1) : ℕ) : ℝ) ≤
        ((∏ j, (qs j - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    refine hle'.trans ?_
    rw [Nat.cast_prod]
    calc ∏ j, ((qs j - 1 : ℕ) : ℝ) ≤ ∏ _j : Fin k, X := by
          apply Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _)
          intro j _
          have h3 : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
          exact h3.trans (hqX j)
      _ = X ^ k := by simp

theorem asm_not_dvd_pred (X : ℝ) (hX : 9 ≤ X) (q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime)
    (h1 : 0.55 * X < q) (h2 : 0.55 * X < q') (h3 : (q' : ℝ) < 0.95 * X) : ¬ q ∣ q' - 1 := by
  intro hdv
  have hq2 : 2 < q := by
    have : (2 : ℝ) < q := by linarith
    exact_mod_cast this
  have hq'2 : 2 < q' := by
    have : (2 : ℝ) < q' := by linarith
    exact_mod_cast this
  have hpos : 0 < q' - 1 := by omega
  obtain ⟨c, hc⟩ := hdv
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  have hc1 : c = 1 := by
    by_contra hne
    have hc2 : 2 ≤ c := by omega
    have h4 : q * 2 ≤ q * c := Nat.mul_le_mul_left q hc2
    generalize q * c = t at hc h4
    have h5 : 2 * q ≤ q' := by omega
    have h6 : (2 * q : ℝ) ≤ q' := by exact_mod_cast h5
    linarith
  subst hc1
  have hodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hodd' : q' % 2 = 1 := (hq'.eq_two_or_odd).resolve_left (by omega)
  omega


theorem asm_not_dvd_pred_P (X : ℝ) (hX : 16 ≤ X) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h1 : X / 2 < p) (h2 : 0.55 * X < q) (h3 : (q : ℝ) < 0.95 * X) : ¬ p ∣ q - 1 := by
  intro hdv
  have hp2 : 2 < p := by
    have : (2 : ℝ) < p := by linarith
    exact_mod_cast this
  have hq2 : 2 < q := by
    have : (2 : ℝ) < q := by linarith
    exact_mod_cast this
  have hpos : 0 < q - 1 := by omega
  obtain ⟨c, hc⟩ := hdv
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  have hc1 : c = 1 := by
    by_contra hne
    have hc2 : 2 ≤ c := by omega
    have h4 : p * 2 ≤ p * c := Nat.mul_le_mul_left p hc2
    generalize p * c = t at hc h4
    have h5 : 2 * p ≤ q := by omega
    have h6 : (2 * p : ℝ) ≤ q := by exact_mod_cast h5
    linarith
  subst hc1
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hodd' : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  omega

theorem asm_Lprime (X : ℝ) (hX : 16 ≤ X) (P : Finset ℕ) (L : ℕ) (hL0 : L ≠ 0)
    (hP : ∀ p ∈ P, p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ p - 1 ∣ L)
    (hLq : ∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ X ^ (0.29 : ℝ))
    {k : ℕ} (qs : Fin k → ℕ) (hq : ∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) :
    ∃ L' : ℕ, L' ≠ 0 ∧ (L' : ℝ) ≤ (L : ℝ) * X ^ k ∧
      (∀ p ∈ P, (∀ j, p ≠ qs j) → Nat.Coprime p L') ∧ (∀ j, Nat.Coprime (qs j) L') ∧
      (∀ p ∈ P, p - 1 ∣ L') ∧ ∀ j, qs j - 1 ∣ L' := by
  have hX0 : 0 < X := by linarith
  have hq2 : ∀ j, 2 ≤ qs j := fun j => (hq j).1.two_le
  obtain ⟨M0, hM0ne, hM0dvd, hM0pf, hM0le⟩ :=
    asm_M0 qs X hq2 (fun j => by have := (hq j).2.2; linarith)
  have hsm : X ^ (0.29 : ℝ) ≤ X / 3 := pl_rpow_le X _ (by linarith) (by norm_num)
  refine ⟨Nat.lcm L M0, Nat.lcm_ne_zero hL0 hM0ne, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Nat.lcm L M0 ≤ L * M0 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hL0 hM0ne))
        (Nat.lcm_dvd (dvd_mul_right L M0) (dvd_mul_left M0 L))
    have h2 : ((Nat.lcm L M0 : ℕ) : ℝ) ≤ ((L * M0 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hM0le (Nat.cast_nonneg _))
  · intro p hpP hpj
    have hpp := (hP p hpP).1
    have hpg := (hP p hpP).2.1
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hd
    have hd' : p ∣ L * M0 := hd.trans (Nat.lcm_dvd_mul L M0)
    rcases (Nat.Prime.dvd_mul hpp).1 hd' with h | h
    · have := hLq p hpp h
      linarith
    · obtain ⟨j, hj⟩ := hM0pf p hpp h
      exact asm_not_dvd_pred_P X hX p (qs j) hpp (hq j).1 hpg (hq j).2.1 (hq j).2.2 hj
  · intro j
    have hqp := (hq j).1
    rw [Nat.Prime.coprime_iff_not_dvd hqp]
    intro hd
    have hd' : qs j ∣ L * M0 := hd.trans (Nat.lcm_dvd_mul L M0)
    rcases (Nat.Prime.dvd_mul hqp).1 hd' with h | h
    · have := hLq _ hqp h
      linarith [(hq j).2.1]
    · obtain ⟨i, hi⟩ := hM0pf _ hqp h
      exact asm_not_dvd_pred X (by linarith) (qs j) (qs i) hqp (hq i).1 (hq j).2.1 (hq i).2.1
        (hq i).2.2 hi
  · intro p hpP
    exact ((hP p hpP).2.2.2).trans (Nat.dvd_lcm_left L M0)
  · intro j
    exact (hM0dvd j).trans (Nat.dvd_lcm_right L M0)

theorem asm_card_P' (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) :
    P.card ≤ (P.filter (fun p => ∀ j, p ≠ qs j)).card + k := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p => ∀ j, p ≠ qs j)
  have hsub : P.filter (fun p => ¬ ∀ j, p ≠ qs j) ⊆ Finset.univ.image qs := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hnot⟩ := hp
    push_neg at hnot
    obtain ⟨j, hj⟩ := hnot
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩
  have h2 : (P.filter (fun p => ¬ ∀ j, p ≠ qs j)).card ≤ k :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem corr_unpack (h : CorrStatement) (hG : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, CorrBody C₁ U₀ X₀ := h hG

theorem ll_unpack (h : LocalLimitStatement) : ∃ M₀ C₄ : ℝ, LLBody M₀ C₄ := h

theorem sup_unpack (h : SupplyLichtmanStatement) : ∃ A₀ X₁ : ℝ, SupBody A₀ X₁ := h.2

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem asm_Fth_one {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hP : ∀ p ∈ P', Nat.Coprime p L') (hq : ∀ j, Nat.Coprime (qs j) L') (ω : ℝ) :
    Fth P' qs ρ (1 : DirichletCharacter ℂ L') ω =
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2 := by
  unfold Fth
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p L').2 (hP p hp)), one_mul]
  · apply Finset.prod_congr rfl
    intro j _
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime (qs j) L').2 (hq j)), one_mul]

theorem asm_exp_le (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : Real.exp h ≤ 1 + 2 * h := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - h) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hc
  have := Real.exp_one_lt_d9
  nlinarith

theorem asm_card_chars (L' : ℕ) [NeZero L'] :
    (Fintype.card (DirichletCharacter ℂ L') : ℝ) ≤ L' := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L'
  rw [Nat.card_eq_fintype_card] at h
  rw [h]
  exact_mod_cast Nat.totient_le L'

theorem asm_card_chars_pos (L' : ℕ) [NeZero L'] :
    0 < (Fintype.card (DirichletCharacter ℂ L') : ℝ) := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L'
  rw [Nat.card_eq_fintype_card] at h
  rw [h]
  exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L'))

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem Jf_exp (p : Par) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : 0 < Lam p ℓ) :
    Real.exp (Jf p ℓ) = 10 ^ 6 * Df p ℓ * ℓ / hf p ℓ := by
  unfold Jf Df hf
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hℓ,
    Real.exp_neg]
  have : Real.exp ((1 - 3 * p.ε0) * ℓ / Lam p ℓ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem Jf_ge (p : Par) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 0 < Lam p ℓ) :
    4 ≤ Jf p ℓ := by
  have hu : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hX : 0 ≤ Xf p ℓ := by
    unfold Xf; exact mul_nonneg (by positivity) (Real.rpow_nonneg hu _)
  have hD : 0 ≤ lDf p ℓ := by
    unfold lDf
    have := Real.rpow_nonneg hX (0.29 : ℝ)
    have : (0 : ℝ) ≤ kf p ℓ := Nat.cast_nonneg _
    positivity
  have hZ : 0 ≤ (1 - 3 * p.ε0) * ℓ / Lam p ℓ := by
    apply div_nonneg _ hL.le
    apply mul_nonneg _ (by linarith)
    linarith
  have h4 : (4 : ℝ) ≤ Real.log ((10 : ℝ) ^ 6) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h27 : Real.exp 1 ≤ 2.72 := by
      have := Real.exp_one_lt_d9
      linarith
    have h1 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 4 ≤ 2.72 ^ 4 := by gcongr
      _ ≤ 10 ^ 6 := by norm_num
  have e : Jf p ℓ = Real.log ((10 : ℝ) ^ 6) + lDf p ℓ + Real.log ℓ +
      (1 - 3 * p.ε0) * ℓ / Lam p ℓ := rfl
  rw [e]
  have q := add_le_add (add_le_add (add_le_add h4 hD) hu) hZ
  linarith [q]

end CarmichaelShort.T11

namespace CarmichaelShort.T11

set_option maxHeartbeats 8000000 in
theorem core_abs (hW : WeightStatement) (hSp : SpreadStatement) (hK : KorseltStatement)
    (hInd : InducedStatement) (hLcm : LcmStatement)
    (hFour : FourierHyp) (hReg : RegionsHyp) (hCnt : CountStepHyp)
    (ε0 A0 C1 U0 C4 M0 X0 X1 : ℝ) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 10)
    (hCB : CorrBody C1 U0 X0) (hLB : LLBody M0 C4) (hSB : SupBody A0 X1)
    (ℓ X D h J T Kc : ℝ) (k : ℕ)
    (hℓ : 1 ≤ ℓ) (hX16 : 16 ≤ X) (hXX0 : X0 ≤ X) (hXX1 : X1 ≤ X)
    (hKdef : Kc = 3 * (2 + U0) * (Real.log X) ^ (A0 - 1) / ε0 ^ 2)
    (hDdef : D = Real.exp (X ^ (0.29 : ℝ) * Real.log X + (k : ℝ) * Real.log X))
    (hhdef : h = Real.exp (-((1 - 3 * ε0) * ℓ / Real.log X)))
    (hTdef : T = 2 * Real.pi ^ 2 * J ^ 2 / (3 * h)) (hJ4 : 4 ≤ J)
    (hJexp : Real.exp J = 10 ^ 6 * D * ℓ / h)
    (hk1 : 1 ≤ k)
    (hcorr : 10 ^ 4 * C1 * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤
      ε0 ^ 2 * (X / (Real.log X) ^ A0))
    (hk2 : 12 * (k : ℝ) * (k : ℝ) * Real.log X ≤ X) (hD : X ≤ D)
    (hM1 : max (k : ℝ) M0 ≤ ℓ / Real.log X - (k : ℝ) / 2)
    (hM2 : C4 * (ℓ / Real.log X - (k : ℝ) / 2) ^ (-(1 / 8 : ℝ)) ≤ 1 / 10)
    (hM3 : 8 * Real.pi * Real.log X ≤ ℓ)
    (hM4 : (ℓ + 1 / 2) * Real.log X ≤ 2 * ℓ * (Real.log X - Real.log 2) ∧
      Real.log 2 < Real.log X)
    (hM5 : 4 * T * D * ℓ ≤ Real.exp ((1 - 2 * ε0) * (ℓ / Real.log X - (k : ℝ) / 2)))
    (hb0 : 2 ≤ ℓ / Real.log X - (k : ℝ))
    (hfin : (1 / 2 - ε0) * ℓ + Real.log (4 * D * ℓ) + (1 - 3 * ε0) * ℓ / Real.log X ≤
      (ℓ / Real.log X - (k : ℝ)) * Real.log ℓ)
    (hN1 : 2 * (k : ℝ) * (Real.log X) ^ A0 ≤ X)
    (hN2 : 16 * ℓ * (Real.log X) ^ (A0 - 1) ≤ ε0 * X)
    (hN3 : 4 * ℓ ^ 2 * (Real.log X) ^ (A0 - 1) ≤ X)
    (hN4 : 96 * (Real.log X) ^ (A0 - 1) ≤ Real.sqrt X)
    (hN5 : Real.log (200 * ℓ) ≤
      1 / (2 * (384 * Real.pi) ^ 2) * (ℓ / Real.log X - (k : ℝ) / 2) /
        (25 * (2 * (Real.log X) ^ A0) ^ 2))
    (hN6 : 5 * (k : ℝ) ≤ ε0 * (X / (2 * (Real.log X) ^ A0)))
    (hK3 : 9 / 2 * Kc * (0.77 : ℝ) ^ k * ℓ ≤ 1 / 2) :
    Real.exp ((1 / 2 - ε0) * ℓ) ≤
      ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard : ℝ) := by
  have hA0 : 1 ≤ A0 := hSB.1
  have hX0pos : 0 < X := by linarith
  have hX9 : 9 ≤ X := by linarith
  have hΛpos : 0 < Real.log X := Real.log_pos (by linarith)
  generalize hΛ' : Real.log X = Λ at *
  have hΛ : Λ = Real.log X := hΛ'.symm
  have hGpos : 0 < Λ ^ (A0 - 1) := Real.rpow_pos_of_pos hΛpos _
  have hGA : Λ ^ A0 = Λ ^ (A0 - 1) * Λ := by
    rw [Real.rpow_sub_one hΛpos.ne']; field_simp
  have hΛA0pos : 0 < Λ ^ A0 := Real.rpow_pos_of_pos hΛpos _
  -- h
  have hh0 : 0 < h := by rw [hhdef]; exact Real.exp_pos _
  have hh1 : h ≤ 1 := by
    rw [hhdef, Real.exp_le_one_iff]
    have : 0 ≤ (1 - 3 * ε0) * ℓ / Λ := by
      apply div_nonneg _ hΛpos.le
      apply mul_nonneg <;> linarith
    linarith
  -- the pool
  obtain ⟨P, L, hPprops, hL0, hLq, hPcard, hlogL⟩ :=
    pl_pool hLcm A0 X hX9 (hSB.2 X hXX1)
  rw [hΛ'] at hPcard hlogL
  have hPX3 : ∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X := by
    intro p hp
    have := hPprops p hp
    exact ⟨this.1, by linarith [this.2.1], this.2.2.1⟩
  have hT0 : 0 < T := by
    rw [hTdef]; have : 0 < J := by linarith
    positivity
  have hc : 10 ^ 4 * C1 * (Real.sqrt X * Λ ^ 2 * Real.log (3 * D * (1 + T))) ≤
      ε0 ^ 2 * (P.card : ℝ) :=
    hcorr.trans (mul_le_mul_of_nonneg_left hPcard (by positivity))
  obtain ⟨qs, hqinj, hqprops, hcb⟩ := hCB.2.2 X hXX0 P hPX3 D T ε0 hD hT0.le hε0
    (by linarith) (by rw [hΛ']; exact hc) ∅ k hk1 (by intro q hq; simp at hq)
    (by rw [hΛ']; simpa using hk2)
  rw [hΛ'] at hcb
  have hq0 : ∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X :=
    fun j => ⟨(hqprops j).1, (hqprops j).2.1, (hqprops j).2.2.1⟩
  obtain ⟨L', hL'0, hL'le, hcopP, hcopQ, hdvdP, hdvdQ⟩ :=
    asm_Lprime X hX16 P L hL0 hPprops hLq qs hq0
  haveI : NeZero L' := ⟨hL'0⟩
  have hL'D : (L' : ℝ) ≤ D := by
    have h1 : (L : ℝ) ≤ Real.exp (X ^ (0.29 : ℝ) * Λ) := by
      have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
      calc (L : ℝ) = Real.exp (Real.log L) := (Real.exp_log this).symm
        _ ≤ _ := Real.exp_le_exp.2 hlogL
    have h2 : X ^ k = Real.exp ((k : ℝ) * Λ) := by
      have : X ^ k = (Real.exp (Real.log X)) ^ k := by rw [Real.exp_log hX0pos]
      rw [this, ← Real.exp_nat_mul, hΛ]
    calc (L' : ℝ) ≤ (L : ℝ) * X ^ k := hL'le
      _ ≤ Real.exp (X ^ (0.29 : ℝ) * Λ) * Real.exp ((k : ℝ) * Λ) := by
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = D := by rw [hDdef, Real.exp_add]
  have hD1 : 1 ≤ D := by linarith
  obtain ⟨Fm, hFinj, hFprops⟩ := hInd L'
  -- P'
  classical
  obtain ⟨P', hP'def⟩ : ∃ P' : Finset ℕ, P' = P.filter (fun p => ∀ j, p ≠ qs j) := ⟨_, rfl⟩
  have hP'mem : ∀ p, p ∈ P' ↔ p ∈ P ∧ ∀ j, p ≠ qs j := by
    intro p; rw [hP'def, Finset.mem_filter]
  have hPP : P' ⊆ P := fun p hp => ((hP'mem p).1 hp).1
  have hcardP' : P.card ≤ P'.card + k := by rw [hP'def]; exact asm_card_P' P qs
  have hkle : (k : ℝ) ≤ X / (2 * Λ ^ A0) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hN1]
  have hcardR : (P.card : ℝ) ≤ (P'.card : ℝ) + k := by exact_mod_cast hcardP'
  have hX2 : X / Λ ^ A0 = 2 * (X / (2 * Λ ^ A0)) := by field_simp
  have hN'low : X / (2 * Λ ^ A0) ≤ (P'.card : ℝ) := by linarith
  have hN'pos : 0 < (P'.card : ℝ) := lt_of_lt_of_le (by positivity) hN'low
  have hP'p : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X := by
    intro p hp
    have := hPprops p ((hP'mem p).1 hp).1
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hP'cop : ∀ p ∈ P', Nat.Coprime p L' := by
    intro p hp
    exact hcopP p ((hP'mem p).1 hp).1 ((hP'mem p).1 hp).2
  have hP'full : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ Nat.Coprime p L' :=
    fun p hp => ⟨(hP'p p hp).1, (hP'p p hp).2.1, (hP'p p hp).2.2, hP'cop p hp⟩
  have hqX3 : ∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X := fun j =>
    ⟨(hq0 j).1, by linarith [(hq0 j).2.1], by linarith [(hq0 j).2.2]⟩
  -- ρ
  obtain ⟨Sp, hSpdef⟩ : ∃ Sp : ℝ, Sp = ∑ p ∈ P', Real.log p := ⟨_, rfl⟩
  obtain ⟨Sq, hSqdef⟩ : ∃ Sq : ℝ, Sq = ∑ j, Real.log (qs j) := ⟨_, rfl⟩
  have hX2pos : 0 < X / 2 := by linarith
  have hlogX2 : Real.log (X / 2) = Λ - Real.log 2 := by
    rw [Real.log_div hX0pos.ne' (by norm_num), hΛ]
  have hlog2 : Real.log 2 < Λ := hM4.2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSp_ub : Sp ≤ (P'.card : ℝ) * Λ := by
    rw [hSpdef]
    calc ∑ p ∈ P', Real.log p ≤ ∑ _p ∈ P', Λ := by
          apply Finset.sum_le_sum
          intro p hp
          rw [hΛ]
          exact Real.log_le_log (by have := (hP'p p hp).1.pos; exact_mod_cast this)
            (hP'p p hp).2.2
      _ = (P'.card : ℝ) * Λ := by simp
  have hSp_lb : (P'.card : ℝ) * (Λ - Real.log 2) ≤ Sp := by
    rw [hSpdef, ← hlogX2]
    calc (P'.card : ℝ) * Real.log (X / 2) = ∑ _p ∈ P', Real.log (X / 2) := by simp
      _ ≤ ∑ p ∈ P', Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log hX2pos (hP'p p hp).2.1.le
  have hSq0 : 0 ≤ Sq := by
    rw [hSqdef]
    apply Finset.sum_nonneg
    intro j _
    exact Real.log_nonneg (by have := (hq0 j).1.one_lt; exact_mod_cast this.le)
  have hSq_ub : Sq ≤ (k : ℝ) * Λ := by
    rw [hSqdef]
    calc ∑ j, Real.log (qs j) ≤ ∑ _j : Fin k, Λ := by
          apply Finset.sum_le_sum
          intro j _
          rw [hΛ]
          exact Real.log_le_log (by have := (hq0 j).1.pos; exact_mod_cast this)
            (by linarith [(hq0 j).2.2])
      _ = (k : ℝ) * Λ := by simp
  have hSppos : 0 < Sp := by
    have : 0 < (P'.card : ℝ) * (Λ - Real.log 2) := mul_pos hN'pos (by linarith)
    linarith
  have hMlow0 : (k : ℝ) ≤ ℓ / Λ - (k : ℝ) / 2 := (le_max_left _ _).trans hM1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hR0pos : 0 < ℓ - (k : ℝ) * Λ / 2 := by
    have : (k : ℝ) / 2 < ℓ / Λ := by linarith
    rw [lt_div_iff₀ hΛpos] at this
    linarith
  obtain ⟨R0, hR0def⟩ : ∃ R0 : ℝ, R0 = ℓ + h / 2 - Sq / 2 := ⟨_, rfl⟩
  have hR0lo : ℓ - (k : ℝ) * Λ / 2 ≤ R0 := by rw [hR0def]; linarith
  have hR0hi : R0 ≤ ℓ + 1 / 2 := by rw [hR0def]; linarith
  have hR0pos' : 0 < R0 := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = R0 / Sp := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρSp : ρ * Sp = R0 := by rw [hρdef]; field_simp
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ρ * P'.card := ⟨_, rfl⟩
  have hMlow : ℓ / Λ - (k : ℝ) / 2 ≤ M := by
    have h1 : ρ * Sp ≤ M * Λ := by
      rw [hMdef]
      calc ρ * Sp ≤ ρ * ((P'.card : ℝ) * Λ) := mul_le_mul_of_nonneg_left hSp_ub hρ0.le
        _ = ρ * P'.card * Λ := by ring
    have h2 : ℓ - (k : ℝ) * Λ / 2 ≤ M * Λ := by linarith
    have h3 : (ℓ - (k : ℝ) * Λ / 2) / Λ ≤ M := by
      rw [div_le_iff₀ hΛpos]; exact h2
    have h4 : (ℓ - (k : ℝ) * Λ / 2) / Λ = ℓ / Λ - (k : ℝ) / 2 := by field_simp
    linarith
  have hMpos : 0 < M := by
    have : 0 < ℓ / Λ - (k : ℝ) / 2 := by linarith
    linarith
  have hMhigh : M ≤ 2 * ℓ / Λ := by
    have h1 : M * (Λ - Real.log 2) ≤ ℓ + 1 / 2 := by
      rw [hMdef]
      calc ρ * P'.card * (Λ - Real.log 2) = ρ * ((P'.card : ℝ) * (Λ - Real.log 2)) := by ring
        _ ≤ ρ * Sp := mul_le_mul_of_nonneg_left hSp_lb hρ0.le
        _ = R0 := hρSp
        _ ≤ ℓ + 1 / 2 := hR0hi
    have hpos : 0 < Λ - Real.log 2 := by linarith
    have h2 : M * Λ * (Λ - Real.log 2) ≤ 2 * ℓ * (Λ - Real.log 2) := by
      calc M * Λ * (Λ - Real.log 2) = (M * (Λ - Real.log 2)) * Λ := by ring
        _ ≤ (ℓ + 1 / 2) * Λ := mul_le_mul_of_nonneg_right h1 hΛpos.le
        _ ≤ 2 * ℓ * (Λ - Real.log 2) := hM4.1
    have h3 : M * Λ ≤ 2 * ℓ := le_of_mul_le_mul_right h2 hpos
    rw [le_div_iff₀ hΛpos]; exact h3
  have hρX : ρ * X ≤ 4 * ℓ * Λ ^ (A0 - 1) := by
    have h1 : ρ * (X / (2 * Λ ^ A0)) ≤ 2 * ℓ / Λ := by
      calc ρ * (X / (2 * Λ ^ A0)) ≤ ρ * (P'.card : ℝ) := mul_le_mul_of_nonneg_left hN'low hρ0.le
        _ = M := hMdef.symm
        _ ≤ 2 * ℓ / Λ := hMhigh
    have h2 : ρ * X = (ρ * (X / (2 * Λ ^ A0))) * (2 * Λ ^ A0) := by field_simp
    rw [h2]
    calc (ρ * (X / (2 * Λ ^ A0))) * (2 * Λ ^ A0) ≤ (2 * ℓ / Λ) * (2 * Λ ^ A0) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * ℓ * Λ ^ (A0 - 1) := by rw [hGA]; field_simp; ring
  have hρη : ρ ≤ ε0 / 4 := by
    have : ρ * X ≤ ε0 / 4 * X := by linarith [hN2, hρX]
    exact le_of_mul_le_mul_right this hX0pos
  have hρ1 : ρ ≤ 1 / 2 := by linarith
  have hρℓ : ρ * ℓ ≤ 1 := by
    have : ρ * ℓ * X ≤ 1 * X := by
      calc ρ * ℓ * X = ℓ * (ρ * X) := by ring
        _ ≤ ℓ * (4 * ℓ * Λ ^ (A0 - 1)) := mul_le_mul_of_nonneg_left hρX (by linarith)
        _ = 4 * ℓ ^ 2 * Λ ^ (A0 - 1) := by ring
        _ ≤ 1 * X := by linarith [hN3]
    exact le_of_mul_le_mul_right this hX0pos
  subst hΛ'
  -- local limit
  have hMcard : max (k : ℝ) M0 ≤ ρ * P'.card := by rw [← hMdef]; exact hM1.trans hMlow
  have hll := hLB.2 X hX16 P' hP'p k qs hqX3 ρ hρ0 hρ1 hMcard
  obtain ⟨⟨hV1, hV2⟩, -, hiii⟩ := hll
  rw [← hMdef] at hV1 hV2 hiii
  -- weight
  obtain ⟨Ψ, Φ, hΨc, hΨ01, hΨs, hΦc, hΦe, hΦi, ha, hb, hcc, hd, he⟩ := hW h hh0 hh1
  have hiii' := hiii h hh0 hh1 Φ hΦc hΦe hb
  have hμ : ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j) = ℓ + h / 2 := by
    rw [← hSpdef, ← hSqdef]; linarith [hρSp, hR0def]
  have hptw : ∀ ω : ℝ, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω *
      ((ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j) : ℝ) : ℂ))) *
      ((∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2) =
      Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω := by
    intro ω
    rw [hμ]
    unfold Gint
    rw [asm_Fth_one P' qs ρ hP'cop hcopQ ω]
    push_cast
    ring
  have hLLr : h / 2 * (2 * Real.pi * (ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 +
        1 / 4 * ∑ j, Real.log (qs j) ^ 2)) ^ (-(1 / 2 : ℝ)) *
      (1 - C4 * M ^ (-(1 / 8 : ℝ))) ≤
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ω in Set.Icc (-(1 / (10 * Real.log X))) (1 / (10 * Real.log X)),
          Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω).re := by
    refine hiii'.trans (le_of_eq ?_)
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun ω _ => hptw ω)]
  -- the hypotheses of `regions`
  have hΦb : ∀ ω, |Φ ω| ≤ h / 2 := fun ω => (hb ω).1
  have hsq : Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) = J := by
    have : 3 * h * T / (2 * Real.pi ^ 2) = J ^ 2 := by
      rw [hTdef]; field_simp
    rw [this, Real.sqrt_sq (by linarith)]
  have hTail : ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤ 10 ^ 3 * (J + 1) ^ 2 * Real.exp (-(2 * J)) := by
    have := hd T hT0 (by rw [hsq]; linarith)
    rwa [hsq] at this
  have hFm : ∀ ϑ : DirichletCharacter ℂ L', IsPrimCond D (Fm ϑ) ∧ (ϑ ≠ 1 → (Fm ϑ).1 ≠ 1) ∧
      ∀ n : ℕ, n.Coprime L' → ϑ (n : ZMod L') = (Fm ϑ).2 (n : ZMod (Fm ϑ).1) := by
    intro ϑ
    obtain ⟨h1, hdv, hprim, hne, hval⟩ := hFprops ϑ
    refine ⟨⟨h1, ?_, hprim⟩, hne, hval⟩
    have : (Fm ϑ).1 ≤ L' := Nat.le_of_dvd (Nat.pos_of_ne_zero hL'0) hdv
    have : ((Fm ϑ).1 : ℝ) ≤ L' := by exact_mod_cast this
    linarith
  have hC4 : C4 * M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10 := by
    rcases le_or_gt 0 C4 with hc4 | hc4
    · have : M ^ (-(1 / 8 : ℝ)) ≤ (ℓ / Real.log X - (k : ℝ) / 2) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hMlow (by norm_num)
      calc C4 * M ^ (-(1 / 8 : ℝ)) ≤ C4 * (ℓ / Real.log X - (k : ℝ) / 2) ^ (-(1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left this hc4
        _ ≤ 1 / 10 := hM2
    · have : 0 ≤ M ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hMpos.le _
      have h5 := mul_nonneg (neg_nonneg.2 hc4.le) this
      linarith
  have hRb : X / (P'.card : ℝ) ≤ 2 * Real.log X ^ A0 := by
    rw [div_le_iff₀ hN'pos]
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log X ^ A0)).1 hN'low
    linarith
  have hRb0 : 0 < X / (P'.card : ℝ) := by positivity
  have hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48 := by
    have h1 : X / (P'.card * Real.log X) = X / (P'.card : ℝ) / Real.log X := by
      field_simp
    rw [h1]
    calc X / (P'.card : ℝ) / Real.log X ≤ 2 * Real.log X ^ A0 / Real.log X :=
          div_le_div_of_nonneg_right hRb hΛpos.le
      _ = 2 * Real.log X ^ (A0 - 1) := by rw [hGA]; field_simp
      _ ≤ Real.sqrt X / 48 := by linarith [hN4]
  have hSp' : ∀ ω : ℝ, ω ≠ 0 → |ω| ≤ 40 →
      1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
        ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 :=
    fun ω h1 h2 => hSp X hX16 P' hP'p hR ω h1 h2
  have hH2 : Real.log (200 * ℓ) ≤ 1 / (2 * (384 * Real.pi) ^ 2) * M /
      (25 * ((X / (P'.card * Real.log X)) * Real.log X) ^ 2) := by
    have e1 : (X / (P'.card * Real.log X)) * Real.log X = X / (P'.card : ℝ) := by
      field_simp
    rw [e1]
    refine hN5.trans ?_
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact mul_le_mul_of_nonneg_left hMlow (by positivity)
    · have : (X / (P'.card : ℝ)) ^ 2 ≤ (2 * Real.log X ^ A0) ^ 2 := by
        apply pow_le_pow_left₀ hRb0.le hRb
      linarith
  have hCorr : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω in exceptionalSet' P T ε0 (Fm ϑ),
      ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖
        ≤ 9 / 2 * Kc * (0.77 : ℝ) ^ k := by
    have hS : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ L')).image Fm, IsPrimCond D χ := by
      intro χ hχ
      obtain ⟨ϑ, -, rfl⟩ := Finset.mem_image.1 hχ
      exact (hFm ϑ).1
    have h1 := hcb _ hS
    have h2 : 0 ≤ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ L')).image Fm).filter
        (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T ε0 χ),
        ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    have h3 := Finset.sum_image (f := fun χ : (Σ f : ℕ, DirichletCharacter ℂ f) =>
        ∫ ω in exceptionalSet' P T ε0 χ,
          ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖)
      (s := (Finset.univ : Finset (DirichletCharacter ℂ L'))) (g := Fm)
      (fun a _ b _ hab => hFinj hab)
    rw [h3] at h1
    have h4 : 3 * (2 + U0) * X / (ε0 ^ 2 * (P.card : ℝ) * Real.log X) ≤ Kc := by
      have hPc : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hPcard
      have hXc : X / (P.card : ℝ) ≤ Real.log X ^ A0 := by
        rw [div_le_iff₀ hPc]
        have := (div_le_iff₀ hΛA0pos).1 hPcard
        linarith
      have e : 3 * (2 + U0) * X / (ε0 ^ 2 * (P.card : ℝ) * Real.log X) =
          3 * (2 + U0) / ε0 ^ 2 * (X / (P.card : ℝ)) / Real.log X := by
        field_simp
      rw [e, hKdef]
      have hU : 0 ≤ 3 * (2 + U0) / ε0 ^ 2 := by
        have : 0 ≤ U0 := hCB.2.1
        positivity
      calc 3 * (2 + U0) / ε0 ^ 2 * (X / (P.card : ℝ)) / Real.log X
          ≤ 3 * (2 + U0) / ε0 ^ 2 * Real.log X ^ A0 / Real.log X := by
            apply div_le_div_of_nonneg_right _ hΛpos.le
            exact mul_le_mul_of_nonneg_left hXc hU
        _ = 3 * (2 + U0) * Real.log X ^ (A0 - 1) / ε0 ^ 2 := by
            rw [hGA]; field_simp
    have h5 : 9 / 2 * (3 * (2 + U0) * X / (ε0 ^ 2 * (P.card : ℝ) * Real.log X)) * (0.77 : ℝ) ^ k ≤
        9 / 2 * Kc * (0.77 : ℝ) ^ k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    linarith
  have hHD : (Fintype.card (DirichletCharacter ℂ L') : ℝ) ≤ D :=
    (asm_card_chars L').trans hL'D
  have hcardpos := asm_card_chars_pos L'
  have h4 : 4 * T * D * ℓ ≤ Real.exp ((1 - 2 * ε0) * M) :=
    hM5.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hMlow (by linarith)))
  have hk5 : 5 * (k : ℝ) ≤ ε0 * (P'.card : ℝ) :=
    hN6.trans (mul_le_mul_of_nonneg_left hN'low hε0.le)
  have hVℓ : 4 * Real.pi * M * Real.log X ^ 2 ≤ ℓ ^ 2 := by
    have : 4 * Real.pi * M * Real.log X ^ 2 ≤ 4 * Real.pi * (2 * ℓ / Real.log X) * Real.log X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hMhigh (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine this.trans ?_
    have e : 4 * Real.pi * (2 * ℓ / Real.log X) * Real.log X ^ 2 = ℓ * (8 * Real.pi * Real.log X) := by
      field_simp
      ring
    rw [e]
    calc ℓ * (8 * Real.pi * Real.log X) ≤ ℓ * ℓ := mul_le_mul_of_nonneg_left hM3 (by linarith)
      _ = ℓ ^ 2 := by ring
  have hreg := hReg L' P P' qs X ℓ h ρ T D ε0 J C4 Kc _ M Φ Fm hX16 hℓ hP'full
    (fun p hp => (hPprops p hp).1.pos) hPP hcardP' (fun j => ⟨(hq0 j).1, hcopQ j⟩) hρ0 hρη hε0
    (by linarith) hh0 hh1 hΦi hΦc hΦb hD1 hHD hT0 hJ4 hJexp hTail hFm hMdef hMpos ⟨hV1, hV2⟩ hVℓ
    hLLr hC4 hSp' hH2 hCorr hK3 h4 hk5
  have hF := hFour L' P' qs ρ ℓ h (fun p hp => (hP'p p hp).1) (fun j => (hq0 j).1) Ψ Φ
    hΦi he
  have hSexp_eq : Sexp L' P' qs ρ ℓ Ψ = ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
      ∑ ϑ : DirichletCharacter ℂ L',
        (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, Gint P' qs ρ ℓ h Φ ϑ ω).re := by
    rw [← hF]; simp
  have hSlow : h / (4 * D * ℓ) ≤ Sexp L' P' qs ρ ℓ Ψ := by
    rw [hSexp_eq]
    refine le_trans ?_ hreg
    have hℓ0 : 0 < ℓ := by linarith
    apply div_le_div_of_nonneg_left hh0.le (by positivity)
    have := mul_le_mul_of_nonneg_right hHD (by positivity : (0 : ℝ) ≤ 4 * ℓ)
    linarith only [this]
  have hcs := hCnt hK L' P' qs hqinj
    (fun p hp => ⟨(hP'p p hp).1, hdvdP p ((hP'mem p).1 hp).1⟩)
    (fun j => ⟨(hq0 j).1, hdvdQ j⟩) (fun p hp j => ((hP'mem p).1 hp).2 j)
    X ℓ h ρ (ℓ / Real.log X - k) Ψ (fun v => (hΨ01 v).1) (fun v => (hΨ01 v).2) hΨs hρ0
    (by linarith) (fun p hp => (hP'p p hp).2.2) (fun j => (hqX3 j).2.2) (by linarith) hb0 rfl
  -- the final inequality
  set b0 : ℝ := ℓ / Real.log X - k with hb0def
  set N : ℝ := ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard : ℝ)
    with hNdef
  have hℓ0 : 0 < ℓ := by linarith
  have hρb : 0 < ρ ^ b0 := Real.rpow_pos_of_pos hρ0 _
  have hs0 : 0 < h / (4 * D * ℓ) := by positivity
  have hρl : ρ ≤ 1 / ℓ := by rw [le_div_iff₀ hℓ0]; exact hρℓ
  have hρb2 : ρ ^ b0 ≤ (1 / ℓ) ^ b0 := Real.rpow_le_rpow hρ0.le hρl (by linarith)
  have hlb : ℓ ^ b0 * ρ ^ b0 ≤ 1 := by
    rw [← Real.mul_rpow hℓ0.le hρ0.le]
    exact Real.rpow_le_one (by positivity) (by linarith only [hρℓ]) (by linarith)
  have hN1' : h / (4 * D * ℓ) * ℓ ^ b0 ≤ N := by
    have h1 : h / (4 * D * ℓ) ≤ N * ρ ^ b0 := hSlow.trans hcs
    have h2 : h / (4 * D * ℓ) * ℓ ^ b0 * ρ ^ b0 ≤ h / (4 * D * ℓ) * 1 := by
      calc h / (4 * D * ℓ) * ℓ ^ b0 * ρ ^ b0 = h / (4 * D * ℓ) * (ℓ ^ b0 * ρ ^ b0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlb hs0.le
    have h3 : h / (4 * D * ℓ) * ℓ ^ b0 * ρ ^ b0 ≤ N * ρ ^ b0 := by linarith
    exact le_of_mul_le_mul_right h3 hρb
  have hlog : (1 / 2 - ε0) * ℓ ≤ Real.log (h / (4 * D * ℓ) * ℓ ^ b0) := by
    have hlh : Real.log h = -((1 - 3 * ε0) * ℓ / Real.log X) := by rw [hhdef, Real.log_exp]
    rw [Real.log_mul hs0.ne' (Real.rpow_pos_of_pos hℓ0 _).ne', Real.log_div hh0.ne'
      (by positivity), Real.log_rpow hℓ0, hlh]
    linarith [hfin]
  calc Real.exp ((1 / 2 - ε0) * ℓ) ≤ Real.exp (Real.log (h / (4 * D * ℓ) * ℓ ^ b0)) :=
        Real.exp_le_exp.2 hlog
    _ = h / (4 * D * ℓ) * ℓ ^ b0 := Real.exp_log (by positivity)
    _ ≤ N := hN1'

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem core_step (hW : WeightStatement) (hSp : SpreadStatement) (hK : KorseltStatement)
    (hInd : InducedStatement) (hLcm : LcmStatement) (hFour : FourierHyp) (hReg : RegionsHyp)
    (hCnt : CountStepHyp) (hKf : KfSpecHyp) (p : Par) (hε0 : 0 < p.ε0)
    (hε1 : p.ε0 ≤ 1 / 10) (hCB : CorrBody p.C1 p.U0 p.X0) (hLB : LLBody p.M0 p.C4)
    (hSB : SupBody p.A0 p.X1) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (nf : NF p ℓ) :
    Real.exp ((1 / 2 - p.ε0) * ℓ) ≤
      ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + hf p ℓ)}.ncard : ℝ) := by
  have hA0 : 1 ≤ p.A0 := hSB.1
  have hL1 : 1 ≤ Lam p ℓ := by linarith [nf.hLam.1, nf.l1]
  have hLpos : 0 < Lam p ℓ := by linarith
  have hk1 : 1 ≤ kf p ℓ := by unfold kf; omega
  exact core_abs hW hSp hK hInd hLcm hFour hReg hCnt p.ε0 p.A0 p.C1 p.U0 p.C4 p.M0 p.X0 p.X1 hε0 hε1 hCB hLB hSB
    ℓ (Xf p ℓ) (Df p ℓ) (hf p ℓ) (Jf p ℓ) (Tf p ℓ) (Kup p ℓ) (kf p ℓ) hℓ nf.hX.1 nf.hX.2.1
    nf.hX.2.2 rfl rfl rfl rfl (Jf_ge p hε1 ℓ hℓ hLpos) (Jf_exp p ℓ (by linarith) hLpos) hk1
    nf.hcorr nf.hk2 nf.hD nf.hM1 nf.hM2 nf.hM3 nf.hM4 nf.hM5 nf.hb0 nf.hfin nf.hN1 nf.hN2 nf.hN3
    nf.hN4 nf.hN5 nf.hN6 (hKf p hε0 hε1 hA0 (hCB.2.1) ℓ hℓ hL1)

theorem short_core (hGRH : ABCarmichael.GRHStatement) (hW : WeightStatement)
    (hSp : SpreadStatement) (hLL : LocalLimitStatement) (hSup : SupplyLichtmanStatement)
    (hK : KorseltStatement) (hInd : InducedStatement) (hCorr : CorrStatement)
    (hLcm : LcmStatement) (hFour : FourierHyp) (hReg : RegionsHyp) (hCnt : CountStepHyp)
    (hKf : KfSpecHyp) (hNF : NumFactsHyp) (ε0 : ℝ) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 10) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (1 / 2 - ε0) ≤
      ({n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - 3 * ε0) * Real.log x / Real.log (Real.log x)))}.ncard : ℝ) := by
  obtain ⟨C1, U0, X0, hCB⟩ := corr_unpack hCorr hGRH
  obtain ⟨M0, C4, hLB⟩ := ll_unpack hLL
  obtain ⟨A0, X1, hSB⟩ := sup_unpack hSup
  obtain ⟨p, hp⟩ : ∃ p : Par, p = ⟨ε0, A0, C1, U0, C4, M0, X0, X1⟩ := ⟨_, rfl⟩
  have hpε : p.ε0 = ε0 := by rw [hp]
  have hnf := hNF p (by rw [hpε]; exact hε0) (by rw [hpε]; exact hε1)
    (by rw [hp]; exact hSB.1) (by rw [hp]; exact hCB.1) (by rw [hp]; exact hCB.2.1)
  obtain ⟨ℓ0, hℓ0⟩ := Filter.eventually_atTop.1 hnf
  refine ⟨Real.exp (max ℓ0 1), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hℓ : max ℓ0 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hℓ1 : 1 ≤ Real.log x := (le_max_right _ _).trans hℓ
  have hnfx := hℓ0 (Real.log x) ((le_max_left _ _).trans hℓ)
  have hexp : Real.exp (Real.log x) = x := Real.exp_log hx0
  have hcore := core_step hW hSp hK hInd hLcm hFour hReg hCnt hKf p (by rw [hpε]; exact hε0) (by rw [hpε]; exact hε1)
    (by rw [hp]; exact hCB) (by rw [hp]; exact hLB) (by rw [hp]; exact hSB) (Real.log x) hℓ1 hnfx
  rw [hpε] at hcore
  have hh0 : 0 < hf p (Real.log x) := Real.exp_pos _
  have hh1 : hf p (Real.log x) ≤ 1 := by
    unfold hf
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (1 - 3 * p.ε0) * Real.log x / Lam p (Real.log x) := by
      apply div_nonneg _ (by linarith [hnfx.hLam.1, hnfx.l1])
      apply mul_nonneg
      · rw [hpε]; linarith
      · linarith
    linarith
  have hhint := hnfx.hint
  rw [hpε] at hhint
  have hfin : {n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - 3 * ε0) * Real.log x / Real.log (Real.log x)))}.Finite := by
    apply (Set.finite_Iic ⌊x + x * Real.exp (-((1 / 2 - 3 * ε0) * Real.log x /
      Real.log (Real.log x)))⌋₊).subset
    intro n hn
    exact Nat.le_floor hn.2.2
  have hsub : {n : ℕ | IsCarmichael n ∧ Real.exp (Real.log x) < n ∧
        (n : ℝ) < Real.exp (Real.log x + hf p (Real.log x))} ⊆
      {n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - 3 * ε0) * Real.log x / Real.log (Real.log x)))} := by
    intro n hn
    obtain ⟨hc, h1, h2⟩ := hn
    rw [hexp] at h1
    refine ⟨hc, h1, ?_⟩
    have e1 : Real.exp (Real.log x + hf p (Real.log x)) = x * Real.exp (hf p (Real.log x)) := by
      rw [Real.exp_add, hexp]
    rw [e1] at h2
    have e2 := asm_exp_le _ hh0.le hh1
    have e3 : 2 * hf p (Real.log x) ≤
        Real.exp (-((1 / 2 - 3 * ε0) * Real.log x / Real.log (Real.log x))) := by
      have : 2 * hf p (Real.log x) = Real.exp (Real.log 2 +
          (-((1 - 3 * p.ε0) * Real.log x / Lam p (Real.log x)))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
        rfl
      rw [this, hpε]
      apply Real.exp_le_exp.2
      linarith
    have : (n : ℝ) ≤ x * (1 + 2 * hf p (Real.log x)) :=
      h2.le.trans (mul_le_mul_of_nonneg_left e2 hx0.le)
    nlinarith
  calc x ^ (1 / 2 - ε0) = Real.exp ((1 / 2 - ε0) * Real.log x) := by
        rw [Real.rpow_def_of_pos hx0]; ring_nf
    _ ≤ _ := hcore
    _ ≤ _ := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem short_intervals_of (hGRH : ABCarmichael.GRHStatement) (hW : WeightStatement)
    (hSp : SpreadStatement) (hLL : LocalLimitStatement) (hSup : SupplyLichtmanStatement)
    (hK : KorseltStatement) (hInd : InducedStatement) (hCorr : CorrStatement)
    (hLcm : LcmStatement) (hFour : FourierHyp) (hReg : RegionsHyp) (hCnt : CountStepHyp)
    (hKf : KfSpecHyp) (hNF : NumFactsHyp) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (1 / 2 - ε) ≤
      ({n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x)))}.ncard : ℝ) := by
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε (3 / 10) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 3 / 10 := by rw [hε']; exact min_le_right _ _
  have hε'2 : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  obtain ⟨x₀, hx₀⟩ := short_core hGRH hW hSp hLL hSup hK hInd hCorr hLcm hFour hReg hCnt hKf hNF (ε' / 3) (by linarith)
    (by linarith)
  refine ⟨max x₀ (Real.exp 2), fun x hx => ?_⟩
  have hxe : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hℓ2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp 2
    linarith
  have hu : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hmain := hx₀ x ((le_max_left _ _).trans hx)
  have e : 3 * (ε' / 3) = ε' := by ring
  rw [e] at hmain
  have hfin : {n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x)))}.Finite := by
    apply (Set.finite_Iic ⌊x + x * Real.exp (-((1 / 2 - ε) * Real.log x /
      Real.log (Real.log x)))⌋₊).subset
    intro n hn
    exact Nat.le_floor hn.2.2
  have hsub : {n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - ε') * Real.log x / Real.log (Real.log x)))} ⊆
      {n : ℕ | IsCarmichael n ∧ x < n ∧ (n : ℝ) ≤
        x + x * Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x)))} := by
    intro n hn
    obtain ⟨hc, h1, h2⟩ := hn
    refine ⟨hc, h1, h2.trans ?_⟩
    have : Real.exp (-((1 / 2 - ε') * Real.log x / Real.log (Real.log x))) ≤
        Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x))) := by
      apply Real.exp_le_exp.2
      have : (1 / 2 - ε) * Real.log x / Real.log (Real.log x) ≤
          (1 / 2 - ε') * Real.log x / Real.log (Real.log x) := by
        apply div_le_div_of_nonneg_right _ hu.le
        apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    linarith [mul_le_mul_of_nonneg_left this hx0.le]
  calc x ^ (1 / 2 - ε) ≤ x ^ (1 / 2 - ε' / 3) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ ≤ _ := hmain
    _ ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin

end CarmichaelShort.T11

theorem solution_local (hGRH : ABCarmichael.GRHStatement) (hW : T11.WeightStatement)
    (hSp : T11.SpreadStatement) (hLL : T11.LocalLimitStatement)
    (hSup : T11.SupplyLichtmanStatement) (hK : T11.KorseltStatement)
    (hInd : T11.InducedStatement) (hCorr : T11.CorrStatement) (hLcm : T11.LcmStatement)
    (hFour : T11.FourierHyp) (hReg : T11.RegionsHyp) (hCnt : T11.CountStepHyp)
    (hKf : T11.KfSpecHyp) (hNF : T11.NumFactsHyp)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ (1 / 2 - ε) ≤
        ({n : ℕ | IsCarmichael n ∧ x < n ∧
          (n : ℝ) ≤ x + x * Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x)))}.ncard : ℝ) :=
  T11.short_intervals_of hGRH hW hSp hLL hSup hK hInd hCorr hLcm hFour hReg hCnt hKf hNF ε hε


theorem solution (hGRH : ABCarmichael.GRHStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ (1 / 2 - ε) ≤
        ({n : ℕ | IsCarmichael n ∧ x < n ∧
          (n : ℝ) ≤ x + x * Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x)))}.ncard : ℝ) := by
  exact CarmichaelShort.T11.short_intervals_of hGRH
    (by intro h hh hh1; exact CarmichaelShort.weight_lemma h hh hh1)
    (by intro X hX P' hP' hR ω hω0 hω; exact CarmichaelShort.spread_lemma X hX P' hP' hR ω hω0 hω)
    (by exact CarmichaelShort.local_limit)
    (by exact CarmichaelShort.supply_lichtman)
    (by intro n a b c d; exact CarmichaelShort.korselt_lemma n a b c d)
    (by intro Q _; exact CarmichaelShort.t12_induced_primitive Q)
    (by intro h; exact CarmichaelShort.correction_primes h)
    (by intro S u y B hy hB hu; exact ACarmichael.lcm_smooth_bound S u y B hy hB hu)
    (by exact @CarmichaelShort.t11_fourier_identity)
    (by exact @CarmichaelShort.t11_regions)
    (by exact @CarmichaelShort.t11_count_step)
    (by exact @CarmichaelShort.t11_kf_spec)
    (by exact @CarmichaelShort.t11_num_facts)
    ε hε
