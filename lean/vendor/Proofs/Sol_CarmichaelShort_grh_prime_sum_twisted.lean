/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.grh_prime_sum_twisted`, Prove2Me theorem e52614f9-3836-508b-a10d-c1bec67c1645
  https://prove2.me/theorems/e52614f9-3836-508b-a10d-c1bec67c1645
Submission eb103b0a-0ac1-469f-b0c1-45581494ef7f by vincentmele,
  submitted 2026-12-23 06:26 UTC, accepted 2026-12-23 06:27 UTC.
Statement by vincentmele, published 2026-12-22 21:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_grh_prime_sum_twisted`;
  34 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_l22_twisted_nonprincipal
import Theorems.Thm_CarmichaelShort_l22_twisted_trivial
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort


/-! Lemma 2.2, step 4: from the twisted von Mangoldt sums (steps 3a and 3b) to the statement over primes. -/

/-- Conclusion of step 3a (`twisted_vonMangoldt_nonprincipal`, proved), for every admissible u. -/
private def Step3aStatement : Prop :=
  ∀ (u : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Set.Ioi 0 →
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|))

/-- Conclusion of step 3b (`twisted_vonMangoldt_trivial`, proved), for every admissible u. -/
private def Step3bStatement : Prop :=
  ∀ (u : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Set.Ioi 0 →
    ∃ C : ℝ, ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
        (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|))

namespace S4h

private noncomputable def GG {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ → ℝ) (Δ Y : ℝ) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
    ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))

private lemma GG_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ → ℝ) (Δ Y : ℝ) (n : ℕ)
    (h : u ((n : ℝ) / Y) = 0) : GG χ u Δ Y n = 0 := by
  simp [GG, h]

private lemma prime_term {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ → ℝ) (Δ Y : ℝ) (hY : 0 < Y) (p : ℕ)
    (hp : p.Prime) :
    ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
        (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      (Y : ℂ) ^ ((Δ : ℂ) * Complex.I) * GG χ u Δ Y p := by
  have h1 : ((p : ℕ) : ℂ) = ((Y : ℝ) : ℂ) * ((((p : ℝ) / Y : ℝ)) : ℂ) := by
    have : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    push_cast; field_simp
  have h2 : (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      (Y : ℂ) ^ ((Δ : ℂ) * Complex.I) * ((((p : ℝ) / Y : ℝ)) : ℂ) ^ ((Δ : ℂ) * Complex.I) := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) / Y := by positivity
    rw [← Complex.mul_cpow_ofReal_nonneg hY.le hp0, ← h1]
  rw [h2]
  unfold GG
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  ring

private lemma prime_tsum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ → ℝ) (Δ Y : ℝ) (hY : 0 < Y) (M : ℕ)
    (hM : ∀ n : ℕ, M ≤ n → u ((n : ℝ) / Y) = 0) :
    (∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
        (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) =
      (Y : ℂ) ^ ((Δ : ℂ) * Complex.I) *
        ∑ n ∈ (Finset.range M).filter Nat.Prime, GG χ u Δ Y n := by
  have h : ∀ p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
        (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      (Y : ℂ) ^ ((Δ : ℂ) * Complex.I) * GG χ u Δ Y (p : ℕ) :=
    fun p => prime_term χ u Δ Y hY p p.2
  have hs : ∑' p : Nat.Primes, GG χ u Δ Y (p : ℕ) =
      ∑ p ∈ ((Finset.range M).subtype Nat.Prime : Finset Nat.Primes), GG χ u Δ Y (p : ℕ) := by
    apply tsum_eq_sum
    intro p hp
    apply GG_eq_zero
    apply hM
    by_contra hlt
    exact hp (Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega)))
  rw [tsum_congr h, tsum_mul_left, hs]
  congr 1
  exact Finset.sum_subtype_eq_sum_filter _

private lemma tsum_n_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ → ℝ) (Δ Y : ℝ) (M : ℕ)
    (hM : ∀ n : ℕ, M ≤ n → u ((n : ℝ) / Y) = 0) :
    (∑' n : ℕ, GG χ u Δ Y n) = ∑ n ∈ Finset.range M, GG χ u Δ Y n := by
  apply tsum_eq_sum
  intro n hn
  apply GG_eq_zero
  apply hM
  simpa using hn

end S4h

namespace S4h
open ArithmeticFunction

private lemma sum_vonM_le (P T : Finset ℕ) (M L : ℕ) (hM : 1 ≤ M)
    (hT : ∀ n ∈ T, n < M ∧ ∃ p k, p.Prime ∧ p ∈ P ∧ k ≤ L ∧ n = p ^ k) :
    ∑ n ∈ T, vonMangoldt n ≤ ((P.card * (L + 1) : ℕ) : ℝ) * Real.log M := by
  have hsub : T ⊆ (P ×ˢ Finset.range (L + 1)).image (fun x => x.1 ^ x.2) := by
    intro n hn
    obtain ⟨_, p, k, _, hp, hk, rfl⟩ := hT n hn
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(p, k), ⟨hp, by omega⟩, rfl⟩
  have hcard : T.card ≤ P.card * (L + 1) := by
    calc T.card ≤ ((P ×ˢ Finset.range (L + 1)).image (fun x => x.1 ^ x.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (P ×ˢ Finset.range (L + 1)).card := Finset.card_image_le
      _ = _ := by simp
  have hterm : ∀ n ∈ T, vonMangoldt n ≤ Real.log M := by
    intro n hn
    obtain ⟨hnM, p, k, hp, _, _, rfl⟩ := hT n hn
    refine vonMangoldt_le_log.trans ?_
    apply Real.log_le_log
    · exact_mod_cast pow_pos hp.pos k
    · exact_mod_cast hnM.le
  calc ∑ n ∈ T, vonMangoldt n ≤ ∑ n ∈ T, Real.log M := Finset.sum_le_sum hterm
    _ = T.card * Real.log M := by simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hcard
        · exact Real.log_nonneg (by exact_mod_cast hM)

private lemma np_mem (M n : ℕ) (hn : n ∈ ((Finset.range M).filter (fun n => ¬ n.Prime)).filter
      (fun n => vonMangoldt n ≠ 0)) :
    n < M ∧ ∃ p k, p.Prime ∧ p ∈ Finset.range (Nat.sqrt M + 1) ∧ k ≤ Nat.log 2 M ∧ n = p ^ k := by
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨⟨hnM, hnp⟩, hne⟩ := hn
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hne)
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this
    exact hnp (by simpa using hp)
  refine ⟨hnM, p, k, hp, ?_, ?_, rfl⟩
  · simp only [Finset.mem_range]
    have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
    have h2 : p * p ≤ M := by have := sq p; omega
    have := Nat.le_sqrt.mpr h2
    omega
  · apply Nat.le_log_of_pow_le (by norm_num)
    have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    omega

private lemma pc_mem (M q n : ℕ) (hq : q ≠ 0) (hn : n ∈ ((Finset.range M).filter (fun n => ¬ Nat.Coprime n q)).filter
      (fun n => vonMangoldt n ≠ 0)) :
    n < M ∧ ∃ p k, p.Prime ∧ p ∈ q.primeFactors ∧ k ≤ Nat.log 2 M ∧ n = p ^ k := by
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨⟨hnM, hnc⟩, hne⟩ := hn
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hne)
  refine ⟨hnM, p, k, hp, ?_, ?_, rfl⟩
  · rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hq⟩
    by_contra hpq
    exact hnc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq))
  · apply Nat.le_log_of_pow_le (by norm_num)
    have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    omega

private lemma nat_le_two_log (a k : ℕ) (ha : 1 ≤ a) (h : 2 ^ k ≤ a) : (k : ℝ) ≤ 2 * Real.log a := by
  have h1 : ((2 : ℝ)) ^ k ≤ a := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma card_primeFactors_le (q : ℕ) (hq : q ≠ 0) : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
  apply nat_le_two_log q _ (Nat.one_le_iff_ne_zero.mpr hq)
  calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

private lemma natlog_le (M : ℕ) (hM : 1 ≤ M) : (Nat.log 2 M : ℝ) ≤ 2 * Real.log M :=
  nat_le_two_log M _ hM (Nat.pow_log_le_self 2 (by omega))

private lemma norm_sum_le_vonM (G : ℕ → ℂ) (B : ℝ) (A : Finset ℕ) (hG : ∀ n ∈ A, ‖G n‖ ≤ B * vonMangoldt n) :
    ‖∑ n ∈ A, G n‖ ≤ B * ∑ n ∈ A.filter (fun n => vonMangoldt n ≠ 0), vonMangoldt n := by
  calc ‖∑ n ∈ A, G n‖ ≤ ∑ n ∈ A, ‖G n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ A, B * vonMangoldt n := Finset.sum_le_sum hG
    _ = B * ∑ n ∈ A, vonMangoldt n := by rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_filter_ne_zero]

end S4h

namespace S4h

private noncomputable def Gt (u : ℝ → ℝ) (Δ Y : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) *
    ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))

private lemma exists_supp (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) :
    ∃ c B : ℝ, 1 ≤ c ∧ 0 ≤ B ∧ (∀ v, c < v → u v = 0) ∧ ∀ v, |u v| ≤ B := by
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hsupp
  obtain ⟨c, hc⟩ := hsupp.isCompact.bddAbove
  refine ⟨max c 1, max B 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro v hv
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hc hmem
    have h2 : c < v := lt_of_le_of_lt (le_max_left _ _) hv
    linarith
  · intro v
    have := hB v
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

private lemma F_norm_le (u : ℝ → ℝ) (B : ℝ) (hB : ∀ v, |u v| ≤ B) (Δ Y : ℝ) (hY : 0 < Y) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖(u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) / Y := by positivity
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have h0 : ((Δ : ℂ) * Complex.I).re = 0 := by simp
  rw [h0, Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hB _

private lemma GG_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ → ℝ) (B : ℝ) (hB : ∀ v, |u v| ≤ B)
    (hB0 : 0 ≤ B) (Δ Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    ‖GG χ u Δ Y n‖ ≤ B * ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [GG]
  · unfold GG
    rw [norm_mul, norm_mul]
    have h1 := χ.norm_le_one (n : ZMod q)
    have h2 := F_norm_le u B hB Δ Y hY n hn
    have h3 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
    rw [h3]
    have h4 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n *
          ‖(u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I)‖
        ≤ 1 * ArithmeticFunction.vonMangoldt n * B := by
          gcongr
      _ = B * ArithmeticFunction.vonMangoldt n := by ring

private lemma Gt_norm_le (u : ℝ → ℝ) (B : ℝ) (hB : ∀ v, |u v| ≤ B)
    (hB0 : 0 ≤ B) (Δ Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    ‖Gt u Δ Y n‖ ≤ B * ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Gt]
  · unfold Gt
    rw [norm_mul]
    have h2 := F_norm_le u B hB Δ Y hY n hn
    have h3 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
    rw [h3]
    have h4 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    calc ArithmeticFunction.vonMangoldt n *
          ‖(u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I)‖
        ≤ ArithmeticFunction.vonMangoldt n * B := by gcongr
      _ = B * ArithmeticFunction.vonMangoldt n := by ring

private lemma one_char_apply {q : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if Nat.Coprime n q then 1 else 0 := by
  by_cases h : Nat.Coprime n q
  · rw [if_pos h]; exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)
  · rw [if_neg h]; exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu))

private lemma Gt_sub_GG_one {q : ℕ} (u : ℝ → ℝ) (Δ Y : ℝ) (n : ℕ) :
    Gt u Δ Y n - GG (1 : DirichletCharacter ℂ q) u Δ Y n =
      if ¬ Nat.Coprime n q then Gt u Δ Y n else 0 := by
  unfold GG
  rw [one_char_apply]
  by_cases h : Nat.Coprime n q
  · rw [if_pos h, if_neg (not_not.mpr h)]
    unfold Gt
    ring
  · rw [if_neg h, if_pos h]
    simp

private lemma principal_diff {q : ℕ} (u : ℝ → ℝ) (B : ℝ) (hB : ∀ v, |u v| ≤ B)
    (hB0 : 0 ≤ B) (Δ Y : ℝ) (hY : 0 < Y) (M : ℕ) :
    ‖(∑ n ∈ Finset.range M, Gt u Δ Y n) -
        ∑ n ∈ Finset.range M, GG (1 : DirichletCharacter ℂ q) u Δ Y n‖ ≤
      B * ∑ n ∈ ((Finset.range M).filter (fun n => ¬ Nat.Coprime n q)).filter
        (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [Gt_sub_GG_one]
  rw [← Finset.sum_filter]
  exact norm_sum_le_vonM (fun n => Gt u Δ Y n) B _ (fun n _ => Gt_norm_le u B hB hB0 Δ Y hY n)

end S4h

namespace S4h
open ArithmeticFunction

private noncomputable def KK (c : ℝ) : ℝ := 1 + Real.log (c + 1)

private lemma KK_ge (c : ℝ) (hc : 1 ≤ c) : 1 ≤ KK c := by
  unfold KK
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ c + 1)
  linarith

private lemma log_ge (Y : ℝ) (hY : Real.exp 4 ≤ Y) : 4 ≤ Real.log Y := by
  have := Real.log_le_log (Real.exp_pos 4) hY
  rwa [Real.log_exp] at this

private lemma one_le_of_exp (Y : ℝ) (hY : Real.exp 4 ≤ Y) : 1 ≤ Y := by
  have := Real.add_one_le_exp (4 : ℝ)
  linarith

private lemma M_le (c Y : ℝ) (hc : 1 ≤ c) (hY : 1 ≤ Y) : ((⌊c * Y⌋₊ + 1 : ℕ) : ℝ) ≤ (c + 1) * Y := by
  have h := Nat.floor_le (by positivity : 0 ≤ c * Y)
  push_cast
  nlinarith

private lemma logM_le (c Y : ℝ) (hc : 1 ≤ c) (hY : Real.exp 4 ≤ Y) :
    Real.log ((⌊c * Y⌋₊ + 1 : ℕ) : ℝ) ≤ KK c * Real.log Y := by
  have hY1 := one_le_of_exp Y hY
  have hl := log_ge Y hY
  have hMpos : (0 : ℝ) < ((⌊c * Y⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ c + 1)
  calc Real.log ((⌊c * Y⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log ((c + 1) * Y) :=
        Real.log_le_log hMpos (M_le c Y hc hY1)
    _ = Real.log (c + 1) + Real.log Y := Real.log_mul (by positivity) (by positivity)
    _ ≤ KK c * Real.log Y := by
        unfold KK
        nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ Real.log Y - 1)]

private lemma L_le (c Y : ℝ) (hc : 1 ≤ c) (hY : Real.exp 4 ≤ Y) :
    ((Nat.log 2 (⌊c * Y⌋₊ + 1) : ℕ) : ℝ) + 1 ≤ 3 * KK c * Real.log Y := by
  have hl := log_ge Y hY
  have hK := KK_ge c hc
  have h1 := natlog_le (⌊c * Y⌋₊ + 1) (by omega)
  have h2 := logM_le c Y hc hY
  nlinarith

private lemma s_le (c Y : ℝ) (hc : 1 ≤ c) (hY : Real.exp 4 ≤ Y) :
    ((Nat.sqrt (⌊c * Y⌋₊ + 1) : ℕ) : ℝ) + 1 ≤ (Real.sqrt (c + 1) + 1) * Real.sqrt Y := by
  have hY1 := one_le_of_exp Y hY
  have h1 := Real.nat_sqrt_le_real_sqrt (a := ⌊c * Y⌋₊ + 1)
  have h2 : Real.sqrt ((⌊c * Y⌋₊ + 1 : ℕ) : ℝ) ≤ Real.sqrt (c + 1) * Real.sqrt Y := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (M_le c Y hc hY1)
  have h3 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  nlinarith

private lemma T1_bound (c Y : ℝ) (hc : 1 ≤ c) (hY : Real.exp 4 ≤ Y) :
    ∑ n ∈ ((Finset.range (⌊c * Y⌋₊ + 1)).filter (fun n => ¬ n.Prime)).filter
        (fun n => vonMangoldt n ≠ 0), vonMangoldt n ≤
      3 * KK c ^ 2 * (Real.sqrt (c + 1) + 1) * Real.sqrt Y * Real.log Y ^ 2 := by
  have hl := log_ge Y hY
  have hK := KK_ge c hc
  have hs := s_le c Y hc hY
  have hL := L_le c Y hc hY
  have hM := logM_le c Y hc hY
  have hX : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hsq : 0 ≤ Real.sqrt (c + 1) := Real.sqrt_nonneg _
  have hM1 : 1 ≤ ⌊c * Y⌋₊ + 1 := by omega
  have h := sum_vonM_le (Finset.range (Nat.sqrt (⌊c * Y⌋₊ + 1) + 1)) _ (⌊c * Y⌋₊ + 1)
    (Nat.log 2 (⌊c * Y⌋₊ + 1)) hM1 (np_mem _)
  generalize ⌊c * Y⌋₊ + 1 = M at h hs hL hM hM1 ⊢
  have hM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  refine h.trans ?_
  rw [Finset.card_range]
  push_cast
  have ha' : 0 ≤ (Real.sqrt (c + 1) + 1) * Real.sqrt Y := by positivity
  have hb' : 0 ≤ 3 * KK c * Real.log Y :=
    mul_nonneg (by linarith) (by linarith)
  have hL0 : 0 ≤ (Nat.log 2 M : ℝ) + 1 := by positivity
  calc ((Nat.sqrt M : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 1) * Real.log (M : ℝ)
      ≤ ((Real.sqrt (c + 1) + 1) * Real.sqrt Y) * (3 * KK c * Real.log Y) *
          (KK c * Real.log Y) :=
        mul_le_mul (mul_le_mul hs hL hL0 ha') hM hM0 (mul_nonneg ha' hb')
    _ = _ := by ring

private lemma T2_bound (c Y : ℝ) (hc : 1 ≤ c) (hY : Real.exp 4 ≤ Y) (q : ℕ) (hq : q ≠ 0) :
    ∑ n ∈ ((Finset.range (⌊c * Y⌋₊ + 1)).filter (fun n => ¬ Nat.Coprime n q)).filter
        (fun n => vonMangoldt n ≠ 0), vonMangoldt n ≤
      6 * KK c ^ 2 * Real.log q * Real.log Y ^ 2 := by
  have hl := log_ge Y hY
  have hK := KK_ge c hc
  have hc2 := card_primeFactors_le q hq
  have hL := L_le c Y hc hY
  have hM := logM_le c Y hc hY
  have hq1 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)
  have hM1 : 1 ≤ ⌊c * Y⌋₊ + 1 := by omega
  have h := sum_vonM_le q.primeFactors _ (⌊c * Y⌋₊ + 1)
    (Nat.log 2 (⌊c * Y⌋₊ + 1)) hM1 (fun n hn => pc_mem _ q n hq hn)
  generalize ⌊c * Y⌋₊ + 1 = M at h hL hM hM1 ⊢
  have hM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  refine h.trans ?_
  push_cast
  have ha' : 0 ≤ 2 * Real.log q := by linarith
  have hb' : 0 ≤ 3 * KK c * Real.log Y :=
    mul_nonneg (by linarith) (by linarith)
  have hL0 : 0 ≤ (Nat.log 2 M : ℝ) + 1 := by positivity
  calc ((q.primeFactors.card : ℝ)) * ((Nat.log 2 M : ℝ) + 1) * Real.log (M : ℝ)
      ≤ (2 * Real.log q) * (3 * KK c * Real.log Y) * (KK c * Real.log Y) :=
        mul_le_mul (mul_le_mul hc2 hL hL0 ha') hM hM0 (mul_nonneg ha' hb')
    _ = _ := by ring

end S4h

/-- Lemma 2.2 (the mission item `CarmichaelShort.grh_prime_sum_twisted`), from steps 3a and 3b. -/
private theorem grh_prime_sum_twisted_of (h3a : Step3aStatement) (h3b : Step3bStatement) (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  obtain ⟨c, B, hc1, hB0, hcz, hB⟩ := S4h.exists_supp u hu hsupp
  obtain ⟨Ca, hCa⟩ := h3a u hu hsupp hpos
  obtain ⟨Cb, hCb⟩ := h3b u hu hsupp hpos
  have hKc := S4h.KK_ge c hc1
  refine ⟨|Ca| + |Cb| + B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) +
    B * (6 * S4h.KK c ^ 2), ?_⟩
  intro q _ χ Δ Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hY1 := S4h.one_le_of_exp Y hY
  have hl4 := S4h.log_ge Y hY
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌊c * Y⌋₊ + 1 := ⟨_, rfl⟩
  have hM : ∀ n : ℕ, M ≤ n → u ((n : ℝ) / Y) = 0 := by
    intro n hn
    apply hcz
    rw [lt_div_iff₀ hY0]
    have h1 := Nat.lt_floor_add_one (c * Y)
    have h2 : ((M : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (M : ℝ) = ⌊c * Y⌋₊ + 1 := by rw [hMdef]; push_cast; ring
    linarith
  rw [S4h.prime_tsum_eq χ u Δ Y hY0 M hM]
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = (Y : ℂ) ^ ((Δ : ℂ) * Complex.I) := ⟨_, rfl⟩
  rw [← hE]
  have hEn : ‖E‖ = 1 := by
    rw [hE, Complex.norm_cpow_eq_rpow_re_of_pos hY0]; simp
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range M) Nat.Prime
    (fun n => S4h.GG χ u Δ Y n)
  have htsum := S4h.tsum_n_eq χ u Δ Y M hM
  have hR1 : ‖∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Prime), S4h.GG χ u Δ Y n‖ ≤
      B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * Real.sqrt Y * Real.log Y ^ 2 := by
    refine (S4h.norm_sum_le_vonM _ B _
      (fun n _ => S4h.GG_norm_le χ u B hB hB0 Δ Y hY0 n)).trans ?_
    have := S4h.T1_bound c Y hc1 hY
    rw [← hMdef] at this
    calc B * _ ≤ B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1) * Real.sqrt Y * Real.log Y ^ 2) :=
          mul_le_mul_of_nonneg_left this hB0
      _ = _ := by ring
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hq0 : (0 : ℝ) < q := by linarith
  have hΔ := abs_nonneg Δ
  have hLq : 1 ≤ Real.log (3 * q * (1 + |Δ|)) := by
    have h3 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h4 : (3 : ℝ) ≤ 3 * q * (1 + |Δ|) := by nlinarith
    have : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h3
    have h5 := Real.log_le_log (by norm_num) h4
    linarith
  have hLb : Real.log (3 * (1 + |Δ|)) ≤ Real.log (3 * q * (1 + |Δ|)) := by
    apply Real.log_le_log (by positivity)
    nlinarith
  have hLqq : Real.log q ≤ Real.log (3 * q * (1 + |Δ|)) := by
    apply Real.log_le_log hq0
    nlinarith
  have hX1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.sqrt Y := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log Y := ⟨_, rfl⟩
  obtain ⟨Lq, hLqdef⟩ : ∃ Lq : ℝ, Lq = Real.log (3 * q * (1 + |Δ|)) := ⟨_, rfl⟩
  rw [← hX, ← hl, ← hLqdef]
  rw [← hX, ← hl] at hR1
  rw [← hX] at hX1
  rw [← hl] at hl4
  rw [← hLqdef] at hLq hLb hLqq
  have hW0 : 0 ≤ X * l ^ 2 * Lq := by positivity
  have hXl : X * l ^ 2 ≤ X * l ^ 2 * Lq := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ X) (sq_nonneg l)]
  have hCa0 := abs_nonneg Ca
  have hCb0 := abs_nonneg Cb
  have hC1 : 0 ≤ B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) := by positivity
  have hC2 : 0 ≤ B * (6 * S4h.KK c ^ 2) := by positivity
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hLb0 : 0 ≤ Real.log (3 * (1 + |Δ|)) := Real.log_nonneg (by nlinarith)
  have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
  have hXl0 : 0 ≤ X * l ^ 2 := by positivity
  have hlogq : Real.log q * l ^ 2 ≤ X * l ^ 2 * Lq := by
    have h1 : Real.log q * l ^ 2 ≤ Lq * l ^ 2 := mul_le_mul_of_nonneg_right hLqq hl2
    have h2 : Lq * l ^ 2 ≤ Lq * (X * l ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    linarith
  by_cases hχ : χ = 1
  · subst hχ
    rw [if_pos rfl]
    obtain ⟨I, hI⟩ : ∃ I : ℂ, I = ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I)) :=
      ⟨_, rfl⟩
    rw [← hI]
    have hYE : (Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I) = (Y : ℂ) * E := by
      rw [Complex.cpow_add _ _ (by exact_mod_cast hY0.ne'), Complex.cpow_one, hE]
    rw [hYE]
    have h3 : ‖(∑' n : ℕ, S4h.Gt u Δ Y n) - (Y : ℂ) * I‖ ≤
        Cb * X * l ^ 2 * Real.log (3 * (1 + |Δ|)) := by
      rw [hI, hX, hl]; exact hCb Δ Y hY
    have hGt : (∑' n : ℕ, S4h.Gt u Δ Y n) = ∑ n ∈ Finset.range M, S4h.Gt u Δ Y n := by
      apply tsum_eq_sum
      intro n hn
      have : u ((n : ℝ) / Y) = 0 := hM n (by simpa using hn)
      simp [S4h.Gt, this]
    have hD := S4h.principal_diff (q := q) u B hB hB0 Δ Y hY0 M
    have hT2 := S4h.T2_bound c Y hc1 hY q (NeZero.ne q)
    rw [← hMdef, ← hl] at hT2
    have hD' : ‖(∑ n ∈ Finset.range M, S4h.Gt u Δ Y n) -
        ∑ n ∈ Finset.range M, S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n‖ ≤
        B * (6 * S4h.KK c ^ 2) * (Real.log q * l ^ 2) := by
      refine hD.trans ?_
      calc _ ≤ B * (6 * S4h.KK c ^ 2 * Real.log q * l ^ 2) := mul_le_mul_of_nonneg_left hT2 hB0
        _ = _ := by ring
    have hkey : E * (∑ n ∈ (Finset.range M).filter Nat.Prime,
          S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n) - I * ((Y : ℂ) * E) =
        E * (-((∑ n ∈ Finset.range M, S4h.Gt u Δ Y n) -
          ∑ n ∈ Finset.range M, S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n) +
          ((∑' n : ℕ, S4h.Gt u Δ Y n) - (Y : ℂ) * I) -
          ∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Prime),
            S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n) := by
      rw [hGt]
      linear_combination E * hsplit
    rw [hkey, norm_mul, hEn, one_mul]
    have e1 := norm_sub_le (-((∑ n ∈ Finset.range M, S4h.Gt u Δ Y n) -
          ∑ n ∈ Finset.range M, S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n) +
          ((∑' n : ℕ, S4h.Gt u Δ Y n) - (Y : ℂ) * I))
        (∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Prime),
            S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n)
    have e2 := norm_add_le (-((∑ n ∈ Finset.range M, S4h.Gt u Δ Y n) -
          ∑ n ∈ Finset.range M, S4h.GG (1 : DirichletCharacter ℂ q) u Δ Y n))
          ((∑' n : ℕ, S4h.Gt u Δ Y n) - (Y : ℂ) * I)
    rw [norm_neg] at e2
    have t1 : B * (6 * S4h.KK c ^ 2) * (Real.log q * l ^ 2) ≤
        B * (6 * S4h.KK c ^ 2) * (X * l ^ 2 * Lq) := mul_le_mul_of_nonneg_left hlogq hC2
    have t2 : Cb * X * l ^ 2 * Real.log (3 * (1 + |Δ|)) ≤ |Cb| * (X * l ^ 2 * Lq) := by
      have : Cb * Real.log (3 * (1 + |Δ|)) ≤ |Cb| * Lq :=
        calc Cb * Real.log (3 * (1 + |Δ|)) ≤ |Cb| * Real.log (3 * (1 + |Δ|)) :=
              mul_le_mul_of_nonneg_right (le_abs_self Cb) hLb0
          _ ≤ |Cb| * Lq := mul_le_mul_of_nonneg_left hLb hCb0
      nlinarith [mul_le_mul_of_nonneg_left this hXl0]
    have t3 : B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * X * l ^ 2 ≤
        B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * (X * l ^ 2 * Lq) := by
      calc B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * X * l ^ 2
          = (B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1))) * (X * l ^ 2) := by ring
        _ ≤ (B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1))) * (X * l ^ 2 * Lq) :=
          mul_le_mul_of_nonneg_left hXl hC1
    have hfin : (|Ca| + |Cb| + B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) +
        B * (6 * S4h.KK c ^ 2)) * X * l ^ 2 * Lq =
        |Ca| * (X * l ^ 2 * Lq) + |Cb| * (X * l ^ 2 * Lq) +
        B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * (X * l ^ 2 * Lq) +
        B * (6 * S4h.KK c ^ 2) * (X * l ^ 2 * Lq) := by ring
    rw [hfin]
    linarith [mul_nonneg hCa0 hW0, e1, e2, hD', h3, hR1, t1, t2, t3]
  · rw [if_neg hχ, sub_zero, norm_mul, hEn, one_mul]
    have h3 : ‖∑' n : ℕ, S4h.GG χ u Δ Y n‖ ≤ Ca * X * l ^ 2 * Lq := by
      rw [hLqdef, hX, hl]; exact hCa q χ hχ Δ Y hY
    have hSpr : (∑ n ∈ (Finset.range M).filter Nat.Prime, S4h.GG χ u Δ Y n) =
        (∑' n : ℕ, S4h.GG χ u Δ Y n) -
          ∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Prime), S4h.GG χ u Δ Y n := by
      rw [htsum]; linear_combination hsplit
    rw [hSpr]
    have e1 := norm_sub_le (∑' n : ℕ, S4h.GG χ u Δ Y n)
        (∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Prime), S4h.GG χ u Δ Y n)
    have t1 : Ca * X * l ^ 2 * Lq ≤ |Ca| * (X * l ^ 2 * Lq) := by
      calc Ca * X * l ^ 2 * Lq = Ca * (X * l ^ 2 * Lq) := by ring
        _ ≤ |Ca| * (X * l ^ 2 * Lq) := mul_le_mul_of_nonneg_right (le_abs_self Ca) hW0
    have t3 : B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * X * l ^ 2 ≤
        B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * (X * l ^ 2 * Lq) := by
      calc B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * X * l ^ 2
          = (B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1))) * (X * l ^ 2) := by ring
        _ ≤ (B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1))) * (X * l ^ 2 * Lq) :=
          mul_le_mul_of_nonneg_left hXl hC1
    have hfin : (|Ca| + |Cb| + B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) +
        B * (6 * S4h.KK c ^ 2)) * X * l ^ 2 * Lq =
        |Ca| * (X * l ^ 2 * Lq) + |Cb| * (X * l ^ 2 * Lq) +
        B * (3 * S4h.KK c ^ 2 * (Real.sqrt (c + 1) + 1)) * (X * l ^ 2 * Lq) +
        B * (6 * S4h.KK c ^ 2) * (X * l ^ 2 * Lq) := by ring
    rw [hfin]
    linarith [mul_nonneg hCb0 hW0, mul_nonneg hC2 hW0, e1, h3, hR1, t1, t3]

private theorem solution_local (h3a : Step3aStatement) (h3b : Step3bStatement) (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := grh_prime_sum_twisted_of h3a h3b hGRH u hu hsupp hpos


theorem _root_.P2MRelease.sol_CarmichaelShort_grh_prime_sum_twisted (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  exact grh_prime_sum_twisted_of
    (by intro u hu hs hp; exact CarmichaelShort.l22_twisted_nonprincipal hGRH u hu hs hp)
    (by intro u hu hs hp; exact CarmichaelShort.l22_twisted_trivial hGRH u hu hs hp)
    hGRH u hu hsupp hpos
