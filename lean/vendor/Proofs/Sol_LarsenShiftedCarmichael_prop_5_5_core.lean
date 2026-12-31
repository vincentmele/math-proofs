/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.prop_5_5_core`, Prove2Me theorem 7c8c65c2-b7d4-54e2-bc73-d20d1cfa621c
  https://prove2.me/theorems/7c8c65c2-b7d4-54e2-bc73-d20d1cfa621c
Submission 31841e12-cca5-43a6-8e6c-50c6d6c3f7a9 by vincentmele,
  submitted 2026-12-28 01:44 UTC, accepted 2026-12-28 01:45 UTC.
Statement by vincentmele, published 2026-12-27 17:52 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_core`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_5_4_large_sieve
import Theorems.Thm_LarsenShiftedCarmichael_p246c_card_chars
import Theorems.Thm_LarsenShiftedCarmichael_p246c_sum_chars
import Theorems.Thm_LarsenShiftedCarmichael_p246c_shift_data
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_data
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_basic
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_order

open LarsenShiftedCarmichael

private lemma l55_norm_one {q N : ℕ} (hN : N ≠ 0) (χ : DirichletCharacter ℂ q) (hχ : χ ^ N = 1)
    {y : ZMod q} (hy : IsUnit y) : ‖χ y‖ = 1 := by
  have h : χ y ^ N = 1 := by
    have := congrArg (fun ψ : DirichletCharacter ℂ q => ψ y) hχ
    simpa [MulChar.pow_apply' _ hN, MulChar.one_apply hy] using this
  exact Complex.norm_eq_one_of_pow_eq_one h hN

private lemma l55_coprime_of_gt (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : ∀ ℓ ∈ q.primeFactors, m < ℓ) :
    Nat.Coprime q m := by
  apply Nat.coprime_of_dvd
  intro k hk hkq hkm
  have := h k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩)
  have := Nat.le_of_dvd hm hkm
  omega

private lemma l55_lt_root (x y : ℕ) (h : y ^ 100 < x) : (y : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 100) := by
  have hr3 : ((x : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = x := by
    have := Real.rpow_inv_natCast_pow (x := (x : ℝ)) (n := 100) (Nat.cast_nonneg x) (by norm_num)
    simpa [one_div] using this
  have hr0 : (0 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg (Nat.cast_nonneg x) _
  by_contra hc
  push_neg at hc
  have h1 : ((x : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 ≤ (y : ℝ) ^ 100 := pow_le_pow_left₀ hr0 hc 100
  rw [hr3] at h1
  have h2 : (x : ℝ) ≤ ((y ^ 100 : ℕ) : ℝ) := by push_cast; exact h1
  have := Nat.cast_le.1 h2
  omega

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_core (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : InE b) (T : ℕ)
    (hLS : HypothesisLS a b T)
    (hP₂ : Filter.Tendsto (fun n₂ => (P2set a T n₂).card) Filter.atTop Filter.atTop)
    (hP₃ : ∀ᶠ n₂ in Filter.atTop, ∀ N : ℕ, ∃ n₃ : ℕ, N ≤ n₃ ∧ (P3set a b T n₂ n₃).Nonempty) :
    ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃) := by
  classical
  have hb0 : b ≠ 0 := by
    obtain ⟨s, hs, h | h⟩ := hb
    · have hs0 : s ≠ 0 := by
        rintro rfl
        have := Int.odd_iff.1 hs
        omega
      rw [h]; exact neg_ne_zero.2 (pow_ne_zero 2 hs0)
    · have hs0 : s ≠ 0 := by
        rintro rfl
        have := Int.odd_iff.1 hs
        omega
      rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0)
  obtain ⟨N₀, hN₀⟩ := lemma_5_4_large_sieve a b ha hb T hLS
  have hev := (hP₃.and (hP₂.eventually_gt_atTop (2 ^ (100 * T) * (2 ^ (100 * T) + 1)))).and
    (Filter.eventually_ge_atTop (max N₀ (max (2 ^ 100 + 1) (b.natAbs ^ 100 + 1))))
  obtain ⟨n₂, ⟨hn₂P3, hn₂card⟩, hn₂ge⟩ := hev.exists
  have hn₂N₀ : N₀ ≤ n₂ := le_trans (le_max_left _ _) hn₂ge
  have hn₂big : 2 ^ 100 < n₂ := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn₂ge
    omega
  have hn₂b : b.natAbs ^ 100 < n₂ := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn₂ge
    omega
  have hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100) := l55_lt_root n₂ _ hn₂b
  obtain ⟨N₃, hN₃⟩ := hN₀ n₂ hn₂N₀
  obtain ⟨n₃, hn₃ge, hSne⟩ := hn₂P3 (max N₃ ((2 * n₂) ^ 100 + 1))
  have hn₃N₃ : N₃ ≤ n₃ := le_trans (le_max_left _ _) hn₃ge
  have hn₃big : (2 * n₂) ^ 100 < n₃ := by
    have := le_trans (le_max_right _ _) hn₃ge
    omega
  have hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100) := by
    have := l55_lt_root n₃ (2 * n₂) hn₃big
    simpa using this
  have h54 := hN₃ n₃ hn₃N₃
  set P2 := P2set a T n₂ with hP2
  set S := P3set a b T n₂ n₃ with hS
  set m := P2.card with hm
  by_contra H
  push_neg at H
  have hn3pow : 2 ^ 100 < n₃ := by
    calc 2 ^ 100 < (2 * n₂) ^ 100 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ < n₃ := hn₃big
  have hSpos : 0 < S.card := Finset.card_pos.2 hSne
  have hmpos : 0 < m := by
    have : 0 < 2 ^ (100 * T) * (2 ^ (100 * T) + 1) := by positivity
    omega
  -- facts for pairs
  have hgood : ∀ p₂ ∈ P2, ∀ p₃ ∈ S,
      IsUnit (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))) ∧
      Even (orderOf (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃)))) := by
    intro p₂ hp₂ p₃ hp₃
    obtain ⟨h2, h3, h23, hp3, hbp, e2, e3, o2, o3, q2p3, f2, f3, c2, c3⟩ :=
      p246c_pair_data a b ha hb0 T n₂ n₃ hn₂big hbn hn₃ p₂ p₃ hp₂ hp₃
    have hcb : Nat.Coprime (halfShift a p₃) b.natAbs :=
      l55_coprime_of_gt _ _ o3.pos (Int.natAbs_pos.2 hb0) (fun ℓ hℓ => lt_trans hbp (f3 ℓ hℓ))
    have hcu : IsUnit (((a * b : ℤ)) : ZMod (halfShift a p₃)) := by
      rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
      have : (a * b).natAbs = b.natAbs := by rcases ha with rfl | rfl <;> simp
      simpa [Int.gcd, this, Nat.coprime_comm] using hcb
    have hpu : IsUnit (p₂ : ZMod (halfShift a p₃)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (l55_coprime_of_gt _ _ o3.pos h2.pos f3).symm
    have hinv : IsUnit (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹) :=
      IsUnit.of_mul_eq_one ((a * b : ℤ) : ZMod (halfShift a p₃)) (ZMod.inv_mul_of_unit _ hcu)
    refine ⟨hinv.mul hpu, ?_⟩
    by_contra hne
    rw [Nat.not_even_iff_odd] at hne
    exact H p₂ p₃ h2 h3 h23 (p246c_pair_basic a b ha hb0 T n₂ n₃ hn₂big hbn hn₃ p₂ p₃ hp₂ hp₃
      (p246c_pair_order a b ha hb0 T n₂ n₃ hn₂big hbn hn₃ p₂ p₃ hp₂ hp₃ hne))
  have hS_facts : ∀ p ∈ S, Odd (halfShift a p) ∧ (halfShift a p).primeFactors.card ≤ 100 ∧
      (∀ ℓ ∈ (halfShift a p).primeFactors, ¬ ℓ ≡ 1 [MOD 2 ^ T]) := by
    intro p hp
    simp only [hS, P3set, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr, hT, hmin, -⟩ := hp
    obtain ⟨-, -, hodd, -, -, hcard⟩ := p246c_shift_data a ha T n₃ p hn3pow hpr h1 h2 hT hmin
    exact ⟨hodd, hcard, hT.2⟩
  have hchi : ∀ p ∈ S, ∀ χ ∈ chars2T T (halfShift a p), χ ^ (2 ^ T) = 1 := by
    intro p hp χ hχ
    simp only [chars2T, Finset.mem_filter] at hχ
    exact hχ.2.2
  have hcard : ∀ p ∈ S, ((chars2T T (halfShift a p)).card : ℝ) ≤ 2 ^ (100 * T) := by
    intro p hp
    obtain ⟨hodd, hω, -⟩ := hS_facts p hp
    have h1 := p246c_card_chars T (halfShift a p) hodd
    have h2 : 2 ^ (T * (halfShift a p).primeFactors.card) ≤ 2 ^ (100 * T) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast h1.trans h2
  -- the character sum identity
  set T₀ : ℂ := ∑ p ∈ S, ∑ χ ∈ chars2T T (halfShift a p),
    χ (((a * b : ℤ) : ZMod (halfShift a p))⁻¹) * ∑ x ∈ P2, χ (x : ZMod (halfShift a p)) with hT₀
  have hT₀eq : T₀ = -((S.card : ℂ) * m) := by
    have h1 : ∀ p ∈ S, ∑ χ ∈ chars2T T (halfShift a p),
        χ (((a * b : ℤ) : ZMod (halfShift a p))⁻¹) * ∑ x ∈ P2, χ (x : ZMod (halfShift a p)) = -(m : ℂ) := by
      intro p hp
      have h2 : ∀ χ ∈ chars2T T (halfShift a p),
          χ (((a * b : ℤ) : ZMod (halfShift a p))⁻¹) * ∑ x ∈ P2, χ (x : ZMod (halfShift a p)) =
          ∑ x ∈ P2, χ (((a * b : ℤ) : ZMod (halfShift a p))⁻¹ * (x : ZMod (halfShift a p))) := by
        intro χ _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (map_mul _ _ _).symm
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      have h3 : ∀ x ∈ P2, ∑ χ ∈ chars2T T (halfShift a p),
          χ (((a * b : ℤ) : ZMod (halfShift a p))⁻¹ * (x : ZMod (halfShift a p))) = -1 := by
        intro x hx
        obtain ⟨hu, hev⟩ := hgood x hx p hp
        obtain ⟨hodd, -, hT'⟩ := hS_facts p hp
        exact p246c_sum_chars T (halfShift a p) hodd hT' _ hu hev
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hT₀, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  -- the inverse of ab is a unit modulo each (p - a)/2
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hmpos
  have hcunit : ∀ p ∈ S, IsUnit (((a * b : ℤ) : ZMod (halfShift a p))⁻¹) := by
    intro p hp
    exact isUnit_of_mul_isUnit_left (y := (x₀ : ZMod (halfShift a p))) (hgood x₀ hx₀ p hp).1
  -- Cauchy–Schwarz
  set σ := S.sigma (fun p => chars2T T (halfShift a p)) with hσ
  have hT₀σ : T₀ = ∑ z ∈ σ, z.2 (((a * b : ℤ) : ZMod (halfShift a z.1))⁻¹) *
      ∑ x ∈ P2, z.2 (x : ZMod (halfShift a z.1)) := by
    rw [hT₀, Finset.sum_sigma']
  have hnorm : ‖T₀‖ ≤ ∑ z ∈ σ, ‖∑ x ∈ P2, z.2 (x : ZMod (halfShift a z.1))‖ := by
    rw [hT₀σ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    obtain ⟨hz1, hz2⟩ := Finset.mem_sigma.1 hz
    rw [norm_mul, l55_norm_one (by positivity : (2 : ℕ) ^ T ≠ 0) z.2 (hchi z.1 hz1 z.2 hz2) (hcunit z.1 hz1), one_mul]
  have hTn : ‖T₀‖ = S.card * m := by
    rw [hT₀eq, norm_neg]
    simp [norm_mul]
  have hCS := sq_sum_le_card_mul_sum_sq (s := σ)
    (f := fun z => ‖∑ x ∈ P2, z.2 (x : ZMod (halfShift a z.1))‖)
  have hσsum : ∑ z ∈ σ, ‖∑ x ∈ P2, z.2 (x : ZMod (halfShift a z.1))‖ ^ 2 =
      ∑ p ∈ S, ∑ χ ∈ chars2T T (halfShift a p), ‖∑ x ∈ P2, χ (x : ZMod (halfShift a p))‖ ^ 2 := by
    rw [hσ, Finset.sum_sigma']
  have hσcard : (σ.card : ℝ) ≤ S.card * 2 ^ (100 * T) := by
    rw [hσ, Finset.card_sigma, Nat.cast_sum]
    calc ∑ p ∈ S, ((chars2T T (halfShift a p)).card : ℝ) ≤ ∑ p ∈ S, (2 : ℝ) ^ (100 * T) :=
          Finset.sum_le_sum fun p hp => hcard p hp
      _ = S.card * 2 ^ (100 * T) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsq : (S.card * m : ℝ) ^ 2 ≤ (σ.card : ℝ) * (((2 : ℝ) ^ (100 * T) + 1) * S.card * m) := by
    have h1 : (S.card * m : ℝ) ≤ ∑ z ∈ σ, ‖∑ x ∈ P2, z.2 (x : ZMod (halfShift a z.1))‖ := by
      rw [← hTn]; exact hnorm
    have h2 : (S.card * m : ℝ) ^ 2 ≤ (∑ z ∈ σ, ‖∑ x ∈ P2, z.2 (x : ZMod (halfShift a z.1))‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    refine h2.trans (hCS.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hσsum]
    exact h54
  set K : ℝ := (2 : ℝ) ^ (100 * T) with hK
  have hK0 : 0 ≤ K := by positivity
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  have hM : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hfin : (m : ℝ) ≤ K * (K + 1) := by
    have h3 : (S.card * m : ℝ) ^ 2 ≤ (S.card * K) * ((K + 1) * S.card * m) := by
      refine hsq.trans ?_
      exact mul_le_mul_of_nonneg_right hσcard (by positivity)
    have h4 : ((S.card : ℝ) ^ 2 * m) * m ≤ ((S.card : ℝ) ^ 2 * m) * (K * (K + 1)) := by
      calc ((S.card : ℝ) ^ 2 * m) * m = (S.card * m : ℝ) ^ 2 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hfinN : m ≤ 2 ^ (100 * T) * (2 ^ (100 * T) + 1) := by
    have : (m : ℝ) ≤ ((2 ^ (100 * T) * (2 ^ (100 * T) + 1) : ℕ) : ℝ) := by
      push_cast; exact hfin
    exact_mod_cast this
  omega
