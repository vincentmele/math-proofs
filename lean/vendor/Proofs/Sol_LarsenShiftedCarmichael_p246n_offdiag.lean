/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_offdiag`, Prove2Me theorem ff2aef0b-9cb2-543a-b80d-d75f54ed9627
  https://prove2.me/theorems/ff2aef0b-9cb2-543a-b80d-d75f54ed9627
Submission 4a843034-4ae2-41e3-8428-662f89654097 by vincentmele,
  submitted 2026-12-30 05:13 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_offdiag`;
  18 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246n_hsl
import Theorems.Thm_LarsenShiftedCarmichael_p246o_mobius_bound
import Theorems.Thm_LarsenShiftedCarmichael_p246n_mvm
import Theorems.Thm_LarsenShiftedCarmichael_p246n_hyp_est
import Theorems.Thm_LarsenShiftedCarmichael_p246n_euler
import Theorems.Thm_LarsenShiftedCarmichael_p246n_euler_tau
import Theorems.Thm_LarsenShiftedCarmichael_p246n_ideal_mult
import Theorems.Thm_LarsenShiftedCarmichael_p246n_ideal_local
import Theorems.Thm_LarsenShiftedCarmichael_p246n_deg_one
import Theorems.Thm_LarsenShiftedCarmichael_p246n_discr

/-! The off-diagonal term through the pure field `F = ℚ(m^{1/s})`, `m = p p'^{s-1}`: the ideal count `a_F` is
multiplicative with local factors `∏ (1 − T^{f_i})⁻¹` and `a_F(ℓ) = ρ(ℓ)` for `ℓ ∤ s m`; so `f = (μ ∗ a_F) ∗ h` with
`h` small (`p246n_euler`); the hyperbola estimate `p246n_hyp_est`, fed with the ideal count of Sunley–Lee
(`p246n_hsl`), the Möbius bounds and the discriminant bound, gives the claim after collecting constants. -/

namespace LarsenShiftedCarmichael.P246nOD

open NumberField Polynomial Finset nonZeroDivisors

/-- The number of ideals of norm `n`. -/
private noncomputable def acnt (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ :=
  (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ)

private lemma od_bridge_nat (F : Type) [Field F] [NumberField F] (N : ℕ) :
    Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) ≤ N} =
      ∑ k ∈ Finset.Icc 1 N, Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 N = Finset.Ioc 0 N from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (N.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma od_bridge (F : Type) [Field F] [NumberField F] (Y : ℝ) (hY : 0 ≤ Y) :
    (Nat.card {I : (Ideal (𝓞 F))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : ℝ) ≤ Y} : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, acnt F n := by
  have h1 : Nat.card {I : (Ideal (𝓞 F))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : ℝ) ≤ Y} =
      Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) ≤ ⌊Y⌋₊} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun I => (Nat.le_floor_iff hY).symm)
  rw [h1, od_bridge_nat]
  push_cast
  rfl

/-- `m = p p'^{s-1}` is not an `s`-th power in `ℚ`. -/
private lemma od_not_pow (s p p' : ℕ) (hs : 2 ≤ s) (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p') :
    ∀ b : ℚ, b ^ s ≠ ((p * p' ^ (s - 1) : ℕ) : ℚ) := by
  intro b hb
  have hfp : Fact p.Prime := ⟨hp⟩
  have hfp' : Fact p'.Prime := ⟨hp'⟩
  have hm0 : (p * p' ^ (s - 1) : ℕ) ≠ 0 := Nat.mul_ne_zero hp.ne_zero (pow_ne_zero _ hp'.ne_zero)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hb
    exact hm0 (by exact_mod_cast hb.symm)
  have h1 := congrArg (padicValRat p) hb
  rw [padicValRat.pow b, padicValRat.of_nat] at h1
  have h2 : padicValNat p (p * p' ^ (s - 1)) = 1 := by
    rw [padicValNat.mul hp.ne_zero (pow_ne_zero _ hp'.ne_zero), padicValNat.self hp.one_lt,
      padicValNat.pow p' (s - 1), padicValNat_primes hpp', mul_zero, add_zero]
  rw [h2] at h1
  have h3 : (s : ℤ) ∣ 1 := ⟨padicValRat p b, by push_cast at h1; linarith⟩
  have h4 := Int.eq_one_of_dvd_one (by positivity) h3
  omega

/-- At most `s` solutions of `z^s = c` in `ZMod ℓ`. -/
private lemma od_rho_le (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) (c : ZMod ℓ) :
    Nat.card {z : ZMod ℓ // z ^ s = c} ≤ s := by
  have := Fact.mk hℓ
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun z => (Polynomial.mem_nthRootsFinset hs c (x := z)).symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe, Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

/-- The coefficients of the off-diagonal sum. -/
private noncomputable def fco (s m q : ℕ) : ℝ :=
  if Squarefree q then ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} : ℝ) - 1) else 0

private lemma fco_one (s m : ℕ) : fco s m 1 = 1 := by
  simp [fco]

private lemma fco_mul (s m a b : ℕ) (hab : a.Coprime b) : fco s m (a * b) = fco s m a * fco s m b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.coprime_zero_left] at hab
    subst hab
    simp [fco_one]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.coprime_zero_right] at hab
    subst hab
    simp [fco_one]
  unfold fco
  by_cases hsa : Squarefree a
  · by_cases hsb : Squarefree b
    · have hsab : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hab, hsa, hsb⟩
      rw [if_pos hsab, if_pos hsa, if_pos hsb, Nat.primeFactors_mul ha.ne' hb.ne',
        Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
    · have : ¬ Squarefree (a * b) := fun h => hsb (Nat.squarefree_mul_iff.mp h).2.2
      rw [if_neg this, if_neg hsb, mul_zero]
  · have : ¬ Squarefree (a * b) := fun h => hsa (Nat.squarefree_mul_iff.mp h).2.1
    rw [if_neg this, if_neg hsa, zero_mul]

private lemma fco_sq (s m ℓ k : ℕ) (hℓ : ℓ.Prime) (hk : 2 ≤ k) : fco s m (ℓ ^ k) = 0 := by
  unfold fco
  have : ¬ Squarefree (ℓ ^ k) := by
    intro h
    have h2 : ℓ * ℓ ∣ ℓ ^ k := by
      rw [← pow_two]
      exact pow_dvd_pow ℓ hk
    exact hℓ.not_isUnit (h ℓ h2)
  rw [if_neg this]

private lemma fco_prime (s m ℓ : ℕ) (hℓ : ℓ.Prime) :
    fco s m ℓ = (Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} : ℝ) - 1 := by
  unfold fco
  rw [if_pos hℓ.prime.squarefree, hℓ.primeFactors, Finset.prod_singleton]

/-- The constant of `p246n_euler`. -/
private noncomputable def A1 : ℝ := Classical.choose p246n_euler

private lemma A1_pos : 0 < A1 := (Classical.choose_spec p246n_euler).1

private lemma od_acnt_one (F : Type) [Field F] [NumberField F] : acnt F 1 = 1 := by
  unfold acnt
  have : Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 1} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((Ideal.absNorm_eq_one_iff.mp a.2).trans
      (Ideal.absNorm_eq_one_iff.mp b.2).symm)⟩, ⟨⟨⊤, Ideal.absNorm_top⟩⟩⟩
  rw [this, Nat.cast_one]

private lemma od_hyp (s p p' : ℕ) (hs : s.Prime) (hs3 : 3 ≤ s) (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hps : p ≠ s) (hp's : p' ≠ s) (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = s)
    (α : F) (hα : α ^ s = ((p * p' ^ (s - 1) : ℕ) : F))
    (hirr : Irreducible (X ^ s - C ((p * p' ^ (s - 1) : ℕ) : ℚ)))
    (AM cM AV cV : ℝ) (hAM : 0 < AM) (hcM : 0 < cM) (hAV : 0 < AV) (hcV : 0 < cV)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      AM * y * Real.exp (-cM * Real.sqrt (Real.log y)))
    (hm : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
      AV * Real.exp (-cV * Real.sqrt (Real.log y)))
    (Q : ℝ) (hQ : 16 ≤ Q) :
    |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, fco s (p * p' ^ (s - 1)) q| ≤
      Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * Q *
        ((dedekindZeta_residue F * AV + 2 * AM * (1 + Real.log Q) ^ s) *
            Real.exp (-(min cM cV / 2) * Real.sqrt (Real.log Q)) +
          ((s : ℝ) + 3) * (((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) * |(discr F : ℝ)| ^ (1 / ((s : ℝ) + 1)) *
            Real.log |(discr F : ℝ)| ^ s) * Q ^ (-1 / ((s : ℝ) + 1)) +
          (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) ∧
    (∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, acnt F n - dedekindZeta_residue F * Y| ≤
      (((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) * |(discr F : ℝ)| ^ (1 / ((s : ℝ) + 1)) *
            Real.log |(discr F : ℝ)| ^ s) * Y ^ (1 - 2 / ((s : ℝ) + 1))) ∧
    (∀ n, 1 ≤ n → 0 ≤ acnt F n) ∧
    (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, acnt F n / n ≤ (1 + Real.log Y) ^ s) := by
  set m := p * p' ^ (s - 1) with hm_def
  have aloc : ∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, acnt F (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} := by
    intro ℓ hℓ
    obtain ⟨g, d, hd1, hds, hdk⟩ := p246n_ideal_local F ℓ hℓ
    refine ⟨g, d, hd1, hF ▸ hds, fun k => ?_⟩
    unfold acnt
    rw [hdk k]
  have amul : ∀ a b, a.Coprime b → acnt F (a * b) = acnt F a * acnt F b := by
    intro a b hab
    unfold acnt
    rw [p246n_ideal_mult F a b hab, Nat.cast_mul]
  have a1 := od_acnt_one F
  have hB : ({s, p, p'} : Finset ℕ).card ≤ 3 := Finset.card_le_three
  have frange : ∀ ℓ, ℓ.Prime → -1 ≤ fco s m ℓ ∧ fco s m ℓ ≤ (s : ℝ) - 1 := by
    intro ℓ hℓ
    rw [fco_prime s m ℓ hℓ]
    have h := od_rho_le ℓ s hℓ (by omega) (m : ZMod ℓ)
    have h' : (Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} : ℝ) ≤ s := by exact_mod_cast h
    constructor
    · have : (0 : ℝ) ≤ Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} := Nat.cast_nonneg _
      linarith
    · linarith
  have fgood : ∀ ℓ, ℓ.Prime → ℓ ∉ ({s, p, p'} : Finset ℕ) → fco s m ℓ = acnt F ℓ - 1 := by
    intro ℓ hℓ hℓB
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓB
    obtain ⟨h1, h2, h3⟩ := hℓB
    have hsm : ¬ ℓ ∣ s * m := by
      intro hd
      rw [hm_def] at hd
      rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
      · exact h1 ((Nat.prime_dvd_prime_iff_eq hℓ hs).mp hd)
      rcases (Nat.Prime.dvd_mul hℓ).mp hd with hd | hd
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hd)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hℓ hp').mp (hℓ.dvd_of_dvd_pow hd))
    rw [fco_prime s m ℓ hℓ]
    unfold acnt
    rw [p246n_deg_one s m ℓ hℓ hsm hirr F hF α hα]
  obtain ⟨h, hfh, hhb⟩ := (Classical.choose_spec p246n_euler).2 s hs3 (acnt F) (fco s m) {s, p, p'} a1 amul
    (fun ℓ hℓ => (aloc ℓ hℓ)) (fco_one s m) (fco_mul s m) (fun ℓ k hℓ hk => fco_sq s m ℓ k hℓ hk) frange
    fgood hB
  obtain ⟨ha0, ha1, hb1⟩ := p246n_euler_tau s (by omega) (acnt F) a1 amul aloc
  have hI : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, acnt F n - dedekindZeta_residue F * Y| ≤
      (((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) * |(discr F : ℝ)| ^ (1 / ((s : ℝ) + 1)) *
            Real.log |(discr F : ℝ)| ^ s) * Y ^ (1 - 2 / ((s : ℝ) + 1)) := by
    intro Y hY
    have h := p246n_hsl F (by rw [hF]; omega) Y (by linarith)
    rw [od_bridge F Y (by linarith), hF] at h
    exact h
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h0 : discr F ≠ 0 := discr_ne_zero F
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h0
    exact_mod_cast this
  have hE : 0 ≤ ((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) * |(discr F : ℝ)| ^ (1 / ((s : ℝ) + 1)) *
            Real.log |(discr F : ℝ)| ^ s := by
    have := Real.log_nonneg hD1
    positivity
  refine ⟨?_, hI, ha0, ha1⟩
  exact p246n_hyp_est s (by omega) (acnt F)
    (fun n => ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * acnt F x.2) h
    (fco s m) (dedekindZeta_residue F) _ _ AM AV cM cV (dedekindZeta_residue_pos F).le hE hAM hAV hcM hcV
    ha0 ha1 (fun n _ => rfl) hb1 hfh hI hhb hM hm Q hQ

private lemma od_upow (u : ℝ) (hu : 1 ≤ u) (n : ℕ) : u ^ n = Real.exp (n * Real.log u) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

private lemma od_E (s : ℕ) (hs3 : 3 ≤ s) (D pp u : ℝ) (hD1 : 1 ≤ D) (hD : D ≤ (s : ℝ) ^ s * pp ^ (s - 1))
    (hpp : 1 ≤ pp) (hu : (s : ℝ) + 1 ≤ u) (hlogpp : Real.log pp ≤ u) :
    ((s : ℝ) + 3) * (((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) * D ^ (1 / ((s : ℝ) + 1)) * Real.log D ^ s) ≤
      pp * u ^ (34 * (s + 1)) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hu1 : 1 ≤ u := by linarith
  have h1 : ((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) ≤ u ^ (29 * (s + 1)) := by
    rw [show (29 * ((s : ℝ) + 1)) = ((29 * (s + 1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hu _
  have h2 : D ^ (1 / ((s : ℝ) + 1)) ≤ s * pp := by
    have hle : D ≤ ((s : ℝ) * pp) ^ (s + 1) := by
      calc D ≤ (s : ℝ) ^ s * pp ^ (s - 1) := hD
        _ ≤ (s : ℝ) ^ (s + 1) * pp ^ (s + 1) := by
          apply mul_le_mul (pow_le_pow_right₀ hs1 (by omega)) (pow_le_pow_right₀ hpp (by omega))
            (by positivity) (by positivity)
        _ = ((s : ℝ) * pp) ^ (s + 1) := by rw [mul_pow]
    have h := Real.rpow_le_rpow (by linarith) hle (show (0 : ℝ) ≤ 1 / ((s : ℝ) + 1) by positivity)
    rw [show (1 / ((s : ℝ) + 1)) = (((s + 1 : ℕ) : ℝ))⁻¹ by push_cast; ring,
      Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h
    rw [show (1 / ((s : ℝ) + 1)) = (((s + 1 : ℕ) : ℝ))⁻¹ by push_cast; ring]
    exact h
  have hlogD0 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h3 : Real.log D ≤ u ^ 3 := by
    have hlog1 : Real.log D ≤ s * Real.log s + (s - 1 : ℕ) * Real.log pp := by
      have := Real.log_le_log (by linarith) hD
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      exact this
    have hls : Real.log s ≤ u := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s by linarith)
      linarith
    have hlpp0 : 0 ≤ Real.log pp := Real.log_nonneg hpp
    have hs1' : ((s - 1 : ℕ) : ℝ) ≤ s := by
      rw [Nat.cast_sub (by omega)]
      simp
    have : Real.log D ≤ s * u + s * u := by
      have e1 : (s : ℝ) * Real.log s ≤ s * u := mul_le_mul_of_nonneg_left hls (by positivity)
      have e2 : ((s - 1 : ℕ) : ℝ) * Real.log pp ≤ s * u :=
        mul_le_mul hs1' hlogpp hlpp0 (by positivity)
      linarith
    have hsu : (s : ℝ) ≤ u := by linarith
    have e3 : (s : ℝ) * u + s * u ≤ 2 * u * u := by nlinarith
    have e4 : 2 * u * u ≤ u ^ 3 := by nlinarith
    linarith
  have h3' : Real.log D ^ s ≤ u ^ (3 * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hlogD0 h3 s
  have h4 : (s : ℝ) + 3 ≤ u ^ 2 := by nlinarith
  have hsu : (s : ℝ) ≤ u := by linarith
  calc ((s : ℝ) + 3) * (((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) * D ^ (1 / ((s : ℝ) + 1)) * Real.log D ^ s)
      ≤ u ^ 2 * (u ^ (29 * (s + 1)) * (u * pp) * u ^ (3 * s)) := by
        apply mul_le_mul h4 _ (by positivity) (by positivity)
        apply mul_le_mul (mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right hsu (by linarith)))
          (by positivity) (by positivity)) h3' (by positivity) (by positivity)
    _ = pp * u ^ (29 * (s + 1) + 3 * s + 3) := by ring
    _ ≤ pp * u ^ (34 * (s + 1)) := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by linarith)

private lemma od_kappa (s : ℕ) (hs3 : 3 ≤ s) (a : ℕ → ℝ) (κ E pp u : ℝ) (hpp : 1 ≤ pp) (hu7 : 7 ≤ u)
    (hsu : (s : ℝ) + 1 ≤ u) (hlogpp : Real.log pp ≤ u) (hE0 : 0 ≤ E) (hE : E ≤ pp * u ^ (34 * (s + 1)))
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s)
    (hI : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n - κ * Y| ≤ E * Y ^ (1 - 2 / ((s : ℝ) + 1))) :
    κ ≤ u ^ (6 * (s + 1)) := by
  have hu1 : 1 ≤ u := by linarith
  set V := pp * u ^ (34 * (s + 1)) with hV
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le hpp (one_le_pow₀ hu1)
  set Y := V ^ (((s : ℝ) + 1) / 2) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hV1 (by positivity)
  have hY0 : 0 < Y := by linarith
  -- the sum of `a` up to `Y`
  have hsumA : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n ≤ Y * (1 + Real.log Y) ^ s := by
    calc ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Y * (a n / n) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          have hnY' : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY0.le).mp hnY
          rw [mul_div_assoc', le_div_iff₀ hn0]
          exact (mul_le_mul_of_nonneg_left hnY' (ha0 n hn1)).trans_eq (mul_comm _ _)
      _ = Y * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n := by rw [Finset.mul_sum]
      _ ≤ Y * (1 + Real.log Y) ^ s := mul_le_mul_of_nonneg_left (ha1 Y hY1) hY0.le
  have hk1 : κ * Y ≤ Y * (1 + Real.log Y) ^ s + E * Y ^ (1 - 2 / ((s : ℝ) + 1)) := by
    have := (abs_le.mp (hI Y hY1)).1
    linarith
  have hYpow : Y ^ (1 - 2 / ((s : ℝ) + 1)) = Y * V⁻¹ := by
    rw [Real.rpow_sub hY0, Real.rpow_one, hY, ← Real.rpow_mul (by linarith)]
    rw [show ((s : ℝ) + 1) / 2 * (2 / ((s : ℝ) + 1)) = 1 by field_simp, Real.rpow_one]
    ring
  have hEV : E * V⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  have hk2 : κ ≤ (1 + Real.log Y) ^ s + 1 := by
    rw [hYpow] at hk1
    have e1 : E * (Y * V⁻¹) ≤ Y := by
      rw [mul_left_comm]
      exact mul_le_of_le_one_right hY0.le hEV
    have : Y * κ ≤ Y * ((1 + Real.log Y) ^ s + 1) := by linarith
    exact le_of_mul_le_mul_left this hY0
  have hlogY : Real.log Y ≤ 18 * u ^ 3 := by
    rw [hY, Real.log_rpow (by linarith), hV, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have hlu : Real.log u ≤ u := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < u by linarith)
      linarith
    have hlu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have e1 : ((34 * (s + 1) : ℕ) : ℝ) * Real.log u ≤ 34 * u * u := by
      push_cast
      have : ((s : ℝ) + 1) * Real.log u ≤ u * u := mul_le_mul hsu hlu hlu0 (by linarith)
      nlinarith
    have hlpp0 : 0 ≤ Real.log pp := Real.log_nonneg hpp
    have e2 : ((s : ℝ) + 1) / 2 * (Real.log pp + ((34 * (s + 1) : ℕ) : ℝ) * Real.log u) ≤
        u / 2 * (u + 34 * u * u) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have huu : u * u ≤ u * u * u := by
      have h0 : (0 : ℝ) ≤ u := by linarith
      nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr hu1)]
    have e3 : u / 2 * (u + 34 * u * u) ≤ 18 * u ^ 3 := by
      have : u ^ 3 = u * u * u := by ring
      rw [this]
      nlinarith [huu]
    linarith
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have h5 : 1 + Real.log Y ≤ u ^ 5 := by
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    have e4 : 19 * u ^ 3 ≤ u ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have e5 : u ^ 2 * u ^ 3 = u ^ 5 := by ring
    linarith
  have h6 : (1 + Real.log Y) ^ s ≤ u ^ (5 * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h5 s
  have h7 : u ^ (5 * s) + 1 ≤ u ^ (6 * (s + 1)) := by
    have e1 : u ^ (5 * s) * u ≤ u ^ (6 * (s + 1)) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hu1 (by omega)
    have e2 : 1 ≤ u ^ (5 * s) := one_le_pow₀ hu1
    nlinarith
  linarith

private lemma od_combine (s : ℕ) (hs3 : 3 ≤ s) (Q pp u κ E AM AV X1 Q1 Q2 : ℝ) (hu7 : 7 ≤ u)
    (hsu : (s : ℝ) + 1 ≤ u) (hlQ : 1 + Real.log Q ≤ u) (hlQ0 : 0 ≤ Real.log Q) (hQ0 : 0 ≤ Q) (hpp : 0 ≤ pp)
    (hAM : 0 < AM) (hAV : 0 < AV) (hκ0 : 0 ≤ κ) (hκ : κ ≤ u ^ (6 * (s + 1)))
    (hE0 : 0 ≤ E) (hE : ((s : ℝ) + 3) * E ≤ pp * u ^ (34 * (s + 1)))
    (hX1 : 0 ≤ X1) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2) :
    Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * Q *
        ((κ * AV + 2 * AM * (1 + Real.log Q) ^ s) * X1 + ((s : ℝ) + 3) * E * Q1 + (1 + Real.log Q) ^ s * Q2) ≤
      Q * Real.exp ((A1 + 40 + Real.log (AV + 2 * AM + 1)) * ((s : ℝ) + 1) * Real.log u) *
        (X1 + pp * Q1 + Q2) := by
  have hu1 : 1 ≤ u := by linarith
  have hlu : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := ((s : ℝ) + 1) * Real.log u with hL
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
    nlinarith
  have hA1 := A1_pos
  have hlog0 : 0 ≤ Real.log (AV + 2 * AM + 1) := Real.log_nonneg (by linarith)
  set G := Real.exp ((A1 + 40 + Real.log (AV + 2 * AM + 1)) * ((s : ℝ) + 1) * Real.log u) with hG
  have hGL : G = Real.exp ((A1 + 40 + Real.log (AV + 2 * AM + 1)) * L) := by rw [hG, hL]; ring_nf
  have hH : Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) ≤ Real.exp (A1 * L) := by
    rw [Real.exp_le_exp, hL, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA1.le
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hsu) (by positivity)
  have hupow : ∀ n : ℕ, u ^ n = Real.exp (n * Real.log u) := od_upow u hu1
  have h1 : (1 + Real.log Q) ^ s ≤ Real.exp L := by
    calc (1 + Real.log Q) ^ s ≤ u ^ s := pow_le_pow_left₀ (by linarith) hlQ s
      _ ≤ u ^ (s + 1) := pow_le_pow_right₀ hu1 (by omega)
      _ = Real.exp L := by rw [hupow, hL]; push_cast; ring_nf
  have h6 : u ^ (6 * (s + 1)) = Real.exp (6 * L) := by rw [hupow, hL]; push_cast; ring_nf
  have h34 : u ^ (34 * (s + 1)) = Real.exp (34 * L) := by rw [hupow, hL]; push_cast; ring_nf
  have hT1 : κ * AV + 2 * AM * (1 + Real.log Q) ^ s ≤ Real.exp ((Real.log (AV + 2 * AM + 1) + 6) * L) := by
    have e1 : κ * AV ≤ AV * Real.exp (6 * L) := by rw [← h6]; nlinarith
    have e2 : (1 + Real.log Q) ^ s ≤ Real.exp (6 * L) :=
      h1.trans (Real.exp_le_exp.mpr (by linarith))
    have e3 : κ * AV + 2 * AM * (1 + Real.log Q) ^ s ≤ (AV + 2 * AM + 1) * Real.exp (6 * L) := by
      have : 0 ≤ Real.exp (6 * L) := (Real.exp_pos _).le
      nlinarith
    calc κ * AV + 2 * AM * (1 + Real.log Q) ^ s ≤ (AV + 2 * AM + 1) * Real.exp (6 * L) := e3
      _ = Real.exp (Real.log (AV + 2 * AM + 1) + 6 * L) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp ((Real.log (AV + 2 * AM + 1) + 6) * L) := by
          rw [Real.exp_le_exp]
          nlinarith
  have hHpos : 0 ≤ Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) := (Real.exp_pos _).le
  have k1 : Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * (κ * AV + 2 * AM * (1 + Real.log Q) ^ s)
      ≤ G := by
    calc _ ≤ Real.exp (A1 * L) * Real.exp ((Real.log (AV + 2 * AM + 1) + 6) * L) :=
          mul_le_mul hH hT1 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((A1 + Real.log (AV + 2 * AM + 1) + 6) * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ G := by rw [hGL, Real.exp_le_exp]; nlinarith
  have k2 : Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * (((s : ℝ) + 3) * E) ≤ pp * G := by
    calc _ ≤ Real.exp (A1 * L) * (pp * Real.exp (34 * L)) := by
          rw [← h34]
          exact mul_le_mul hH hE (by positivity) (Real.exp_pos _).le
      _ = pp * Real.exp ((A1 + 34) * L) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ pp * G := by
          apply mul_le_mul_of_nonneg_left _ hpp
          rw [hGL, Real.exp_le_exp]
          nlinarith
  have k3 : Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * (1 + Real.log Q) ^ s ≤ G := by
    calc _ ≤ Real.exp (A1 * L) * Real.exp L := mul_le_mul hH h1 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((A1 + 1) * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ G := by rw [hGL, Real.exp_le_exp]; nlinarith
  have expand : Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * Q *
        ((κ * AV + 2 * AM * (1 + Real.log Q) ^ s) * X1 + ((s : ℝ) + 3) * E * Q1 + (1 + Real.log Q) ^ s * Q2) =
      Q * ((Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * (κ * AV + 2 * AM * (1 + Real.log Q) ^ s)) * X1 +
        (Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * (((s : ℝ) + 3) * E)) * Q1 +
        (Real.exp (A1 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) * (1 + Real.log Q) ^ s) * Q2) := by ring
  rw [expand]
  have : Q * (G * X1 + pp * G * Q1 + G * Q2) = Q * G * (X1 + pp * Q1 + Q2) := by ring
  rw [← this]
  apply mul_le_mul_of_nonneg_left _ hQ0
  have a1 := mul_le_mul_of_nonneg_right k1 hX1
  have a2 := mul_le_mul_of_nonneg_right k2 hQ1
  have a3 := mul_le_mul_of_nonneg_right k3 hQ2
  linarith

end LarsenShiftedCarmichael.P246nOD

open LarsenShiftedCarmichael LarsenShiftedCarmichael.P246nOD Polynomial NumberField in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_offdiag : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ s p p' : ℕ, s.Prime → 3 ≤ s → p.Prime → p'.Prime → p ≠ p' → p ≠ s → p' ≠ s → ∀ Q : ℝ, 16 ≤ Q →
      |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| ≤
        Q * Real.exp (A * (s + 1) * Real.log (s + Real.log Q + Real.log (p * p'))) *
          (Real.exp (-c * Real.sqrt (Real.log Q)) + (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) +
            Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
  obtain ⟨AM, cM, hAM, hcM, hM⟩ := p246o_mobius_bound
  obtain ⟨AV, cV, hAV, hcV, hm⟩ := p246n_mvm AM cM hAM hcM hM
  have hlog0 : 0 ≤ Real.log (AV + 2 * AM + 1) := Real.log_nonneg (by linarith)
  refine ⟨A1 + 40 + Real.log (AV + 2 * AM + 1), min cM cV / 2, by linarith [A1_pos],
    by positivity, ?_⟩
  intro s p p' hs hs3 hp hp' hpp' hps hp's Q hQ
  have hirr : Irreducible (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ))) :=
    X_pow_sub_C_irreducible_of_prime hs (od_not_pow s p p' hs.two_le hp hp' hpp')
  haveI : Fact (Irreducible (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) := ⟨hirr⟩
  have hf0 : (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ))) ≠ 0 := hirr.ne_zero
  haveI : FiniteDimensional ℚ (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) :=
    (AdjoinRoot.powerBasis hf0).finite
  haveI : CharZero (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  haveI : NumberField (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) := ⟨⟩
  have hF : Module.finrank ℚ (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) = s := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hα : (AdjoinRoot.root (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) ^ s =
      (((p * p' ^ (s - 1) : ℕ) : AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ))))) := by
    have h0 := AdjoinRoot.eval₂_root (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
    exact h0.trans (map_natCast (AdjoinRoot.of _) _)
  obtain ⟨hbound, hI, ha0, ha1⟩ := od_hyp s p p' hs hs3 hp hp' hpp' hps hp's _ hF _ hα hirr AM cM AV cV
    hAM hcM hAV hcV hM hm Q hQ
  have hD := p246n_discr s p p' hs hp hp' hpp' hps hp's _ hF _ hα
  -- the size parameter `u`
  have hp2 := hp.two_le
  have hp2' := hp'.two_le
  have hpp6 : (6 : ℝ) ≤ (p : ℝ) * p' := by
    have : 6 ≤ p * p' := by
      rcases lt_or_gt_of_ne hpp' with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast this
  have hQ0 : 0 < Q := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hlQ : 2.7 ≤ Real.log Q := by
    have : Real.log 16 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlpp : 1.3 ≤ Real.log ((p : ℝ) * p') := by
    have : Real.log 4 ≤ Real.log ((p : ℝ) * p') := Real.log_le_log (by norm_num) (by linarith)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hs3' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  have hu7 : 7 ≤ (s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p') := by linarith
  have hsu : (s : ℝ) + 1 ≤ (s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p') := by linarith
  have hlQu : 1 + Real.log Q ≤ (s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p') := by linarith
  have hppu : Real.log ((p : ℝ) * p') ≤ (s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p') := by linarith
  have hD1 : (1 : ℝ) ≤ |(discr (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) : ℝ)| := by
    have : (1 : ℤ) ≤ |discr (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ))))| :=
      Int.one_le_abs (discr_ne_zero _)
    exact_mod_cast this
  have hE := od_E s hs3 _ ((p : ℝ) * p') _ hD1 hD (by linarith) hsu hppu
  have hE0 : 0 ≤ ((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) *
      |(discr (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) : ℝ)| ^ (1 / ((s : ℝ) + 1)) *
      Real.log |(discr (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) : ℝ)| ^ s := by
    have := Real.log_nonneg hD1
    positivity
  have hE' : ((s : ℝ) + 1) ^ (29 * ((s : ℝ) + 1)) *
      |(discr (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) : ℝ)| ^ (1 / ((s : ℝ) + 1)) *
      Real.log |(discr (AdjoinRoot (X ^ s - C (((p * p' ^ (s - 1) : ℕ) : ℚ)))) : ℝ)| ^ s ≤
      (p : ℝ) * p' * ((s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p')) ^ (34 * (s + 1)) := by
    refine le_trans ?_ hE
    nlinarith
  have hκ := od_kappa s hs3 _ _ _ ((p : ℝ) * p') _ (by linarith) hu7 hsu hppu hE0 hE' ha0 ha1 hI
  refine hbound.trans ?_
  exact od_combine s hs3 Q ((p : ℝ) * p') _ _ _ AM AV _ _ _ hu7 hsu hlQu (by linarith) hQ0.le
    (by linarith) hAM hAV (dedekindZeta_residue_pos _).le hκ hE0 hE (Real.exp_pos _).le
    (Real.rpow_nonneg hQ0.le _) (Real.rpow_nonneg hQ0.le _)
