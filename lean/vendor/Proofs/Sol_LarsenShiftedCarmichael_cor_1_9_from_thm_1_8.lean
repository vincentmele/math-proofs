/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_1_9_from_thm_1_8`, Prove2Me theorem e88ae758-0a46-515c-b800-80f8333d5004
  https://prove2.me/theorems/e88ae758-0a46-515c-b800-80f8333d5004
Submission 796dc903-98ed-469c-8e11-4bc3cff4b434 by vincentmele,
  submitted 2026-12-29 20:20 UTC, accepted 2026-12-29 20:21 UTC.
Statement by vincentmele, published 2026-12-29 18:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace P257E2
open LarsenShiftedCarmichael

private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_dvd_totient {n : ℕ} (hn : n ≠ 0) : carLam n ∣ Nat.totient n := by
  rw [carLam_eq hn]; exact ArithmeticFunction.carmichael_dvd_totient n

private lemma compat_zero {m : ℕ} (hm : 0 < m) (hc : Nat.Coprime m (2 * Nat.totient m)) :
    IsCompatible 0 m := by
  have hg : Int.gcd 0 m = m := by simp
  have hcop : Nat.Coprime (Nat.totient m) m :=
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hc).symm
  have h1 : Nat.gcd (carLam m) m = 1 :=
    Nat.Coprime.coprime_dvd_left (carLam_dvd_totient hm.ne') hcop
  unfold IsCompatible
  rw [hg]
  refine ⟨hc, ?_, ?_⟩
  · rw [h1]; simp
  · rintro ⟨h36, -⟩
    have h2m : 2 ∣ m := dvd_trans (by norm_num) h36
    have : 2 ∣ Nat.gcd m (2 * Nat.totient m) := Nat.dvd_gcd h2m (dvd_mul_right 2 _)
    rw [hc] at this
    omega

private lemma tot_real (n : ℕ) : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma tot_ratio_le {Q n : ℕ} (hQ : 0 < Q) (hdvd : Q ∣ n) (hn : 0 < n) :
    (Nat.totient n : ℝ) / n ≤ (Nat.totient Q : ℝ) / Q := by
  rw [tot_real n, tot_real Q]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hQ' : (Q : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hn', mul_div_cancel_left₀ _ hQ']
  apply Finset.prod_le_prod_of_subset_of_le_one (Nat.primeFactors_mono hdvd hn.ne')
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · intro p hp _
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith

end P257E2

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8
    (h18 : ∀ (m : ℕ), 0 < m → ∀ (r : ℤ), IsCompatible r m → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ))
    (herdos : ∀ ε : ℝ, 0 < ε →
      ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (Nat.totient Q) ∧ (Nat.totient Q : ℝ) / Q < ε) :
    (∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite) := by
  have ha : ∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ) :=
    fun m hm hc ε hε => h18 m hm 0 (P257E2.compat_zero hm hc) ε hε
  refine ⟨ha, ?_⟩
  intro ε hε
  obtain ⟨Q, hQodd, hQsq, hQcop, hQlt⟩ := herdos ε hε
  have hQpos : 0 < Q := hQodd.pos
  have h2Q : Nat.Coprime 2 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by
    obtain ⟨k, hk⟩ := hQodd; omega)
  have hcQ : Nat.Coprime Q (2 * Nat.totient Q) := Nat.Coprime.mul_right h2Q.symm hQcop
  obtain ⟨x₀, hx₀⟩ := ha Q hQpos hcQ (1 / 216) (by norm_num)
  by_contra hinf
  have hfin := Set.not_infinite.1 hinf
  set A := {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε} with hA
  set X : ℝ := max x₀ (((A.ncard : ℝ) + 1) ^ 216) with hX
  have h1 := hx₀ X (le_max_left _ _)
  have hle : carmichaelCountAP 0 Q X ≤ A.ncard := by
    unfold carmichaelCountAP
    apply Set.ncard_le_ncard _ hfin
    intro n hn
    obtain ⟨hn1, hn2, -⟩ := hn
    have hQn : Q ∣ n := by exact_mod_cast Int.modEq_zero_iff_dvd.1 hn2
    refine ⟨hn1, lt_of_le_of_lt (P257E2.tot_ratio_le hQpos hQn (by have := hn1.1; omega)) hQlt⟩
  have h2 : (A.ncard : ℝ) + 1 ≤ X ^ ((1 : ℝ) / 216) := by
    have hX2 : ((A.ncard : ℝ) + 1) ^ 216 ≤ X := le_max_right _ _
    have h3 := Real.rpow_le_rpow (by positivity) hX2 (show (0 : ℝ) ≤ 1 / 216 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    exact h3
  have h4 : X ^ ((1 : ℝ) / 108 - 1 / 216) = X ^ ((1 : ℝ) / 216) := by norm_num
  rw [h4] at h1
  have h5 : (carmichaelCountAP 0 Q X : ℝ) ≤ A.ncard := by exact_mod_cast hle
  linarith
