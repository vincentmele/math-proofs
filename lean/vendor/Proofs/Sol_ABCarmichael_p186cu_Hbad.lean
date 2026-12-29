/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_Hbad`, Prove2Me theorem 45207e58-84b7-5430-8da2-7617cfbff61f
  https://prove2.me/theorems/45207e58-84b7-5430-8da2-7617cfbff61f
Submission b1257e1c-cfdd-4403-a6b3-fe3570fc2f63 by vincentmele,
  submitted 2026-12-23 07:14 UTC, accepted 2026-12-23 07:16 UTC.
Statement by vincentmele, published 2026-12-23 07:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_Hbad`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_h_weight_lemma
import Theorems.Thm_ArtinPrimitiveRoots_mertens_prime_reciprocals
open Real Filter
open scoped Topology

namespace ABCarmichael


private lemma p186cu_W (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ C Cd : ℝ, 0 < κ ∧ 0 ≤ C ∧
      (∀ M : ℝ, 1 ≤ M →
        |(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤
          2 * C * M ^ (-(1 : ℝ) / 3)) ∧
      (∀ t : ℝ, 0 < t → ∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊, hWeight c a k₁ r m ≤ Cd) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) := by
  obtain ⟨κ, γ, C, hκ, -, hb, hc', hd, -⟩ := h_weight_lemma c hc a ha hca k₁ hk₁ r hr
  refine ⟨κ, |C|, C, hκ, abs_nonneg _, ?_, ?_, hc'⟩
  · intro M hM1
    have hM0 : 0 < M := by linarith
    have h1 := hb M hM1
    have h2 := hb (2 * M) (by linarith)
    have hsplit : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m =
        (∑ d ∈ Finset.Icc 1 ⌊2 * M⌋₊, hWeight c a k₁ r d) - ∑ d ∈ Finset.Icc 1 ⌊M⌋₊, hWeight c a k₁ r d := by
      have hle : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_le_floor (by linarith)
      have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
        intro n; ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [e, e]
      have := Finset.sum_Ioc_consecutive (fun d => hWeight c a k₁ r d) (Nat.zero_le ⌊M⌋₊) hle
      linarith
    rw [hsplit]
    have hlog : Real.log (2 * M) = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
    have hCnn : 0 ≤ C := by
      have h0 := abs_nonneg (∑ d ∈ Finset.Icc 1 ⌊M⌋₊, hWeight c a k₁ r d - (κ * Real.log M + γ))
      have hp : 0 < M ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hM0 _
      by_contra hneg
      push Not at hneg
      nlinarith
    have hpow : (2 * M) ^ (-(1 : ℝ) / 3) ≤ M ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hM0 (by linarith) (by norm_num)
    have hC2 : C * (2 * M) ^ (-(1 : ℝ) / 3) ≤ C * M ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hpow hCnn
    rw [abs_le] at h1 h2 ⊢
    rw [hlog] at h2
    rw [abs_of_nonneg hCnn]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · intro t ht
    have h := hd t ht
    refine le_trans ?_ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      have h1 : t < m := by
        have := Nat.lt_floor_add_one t
        have h2 : (⌊t⌋₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
        linarith
      have h2 : (m : ℝ) ≤ 2 * t := by
        have h3 : (m : ℝ) ≤ ⌊2 * t⌋₊ := by exact_mod_cast hm.2
        exact h3.trans (Nat.floor_le (by linarith))
      refine ⟨⟨?_, ?_⟩, h1⟩
      · have : (⌊t⌋₊ : ℕ) < m := hm.1
        omega
      · exact Nat.le_floor (by linarith)
    · intro m _ _
      unfold hWeight; split_ifs
      · positivity
      · exact le_rfl



private lemma p186cu_comb (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (Mx x β θ : ℝ) (hMx : 1 ≤ Mx) (hx : 0 < x)
    (hMθ : 2 * Mx ≤ x ^ θ) (hn : 0 < ((c : ℤ) * a).natAbs * k₁)
    (hβx : (((c : ℤ) * a).natAbs * k₁ : ℝ) < x ^ β)
    (hmul : ∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) :
    ∑ m ∈ (Finset.Ioc ⌊Mx⌋₊ ⌊2 * Mx⌋₊).filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
        hWeight c a k₁ r m ≤
      ∑ ℓ ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ β < ℓ),
        (∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m') / ((ℓ : ℝ) - 1) := by
  have hnn : ∀ m, 0 ≤ hWeight c a k₁ r m := by
    intro m; unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  set I := Finset.Ioc ⌊Mx⌋₊ ⌊2 * Mx⌋₊ with hI
  set Ls := (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ β < ℓ) with hLs
  have hmx : ∀ m ∈ I, 0 < m ∧ (m : ℝ) ≤ x ^ θ := by
    intro m hm
    rw [hI, Finset.mem_Ioc] at hm
    refine ⟨by omega, ?_⟩
    have h3 : (m : ℝ) ≤ ⌊2 * Mx⌋₊ := by exact_mod_cast hm.2
    exact h3.trans ((Nat.floor_le (by linarith)).trans hMθ)
  calc ∑ m ∈ I.filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ), hWeight c a k₁ r m
      ≤ ∑ m ∈ I.filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
          ∑ ℓ ∈ Ls, (if ℓ ∣ m then hWeight c a k₁ r m else 0) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨ℓ, hℓ, hℓx⟩ := hm.2
        rw [Nat.mem_primeFactors] at hℓ
        have hmm := hmx m hm.1
        have hℓm : ℓ ≤ m := Nat.le_of_dvd hmm.1 hℓ.2.1
        have hℓL : ℓ ∈ Ls := by
          rw [hLs, Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hℓ.1, hℓx⟩
          have : ℓ ≤ ⌊x ^ θ⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hℓm) hmm.2)
          omega
        have := Finset.single_le_sum (f := fun ℓ' => if ℓ' ∣ m then hWeight c a k₁ r m else 0)
          (fun ℓ' _ => by split_ifs <;> [exact hnn m; exact le_rfl]) hℓL
        simpa [hℓ.2.1] using this
    _ ≤ ∑ m ∈ I, ∑ ℓ ∈ Ls, (if ℓ ∣ m then hWeight c a k₁ r m else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro m _ _
        apply Finset.sum_nonneg
        intro ℓ _
        split_ifs
        · exact hnn m
        · exact le_rfl
    _ = ∑ ℓ ∈ Ls, ∑ m ∈ I, (if ℓ ∣ m then hWeight c a k₁ r m else 0) := Finset.sum_comm
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        rw [hLs, Finset.mem_filter] at hℓ
        have hℓp := hℓ.2.1
        have hℓx := hℓ.2.2
        have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
        have hℓnd : ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ := by
          intro hd
          have := Nat.le_of_dvd hn hd
          have h2 : (ℓ : ℝ) ≤ (((c : ℤ) * a).natAbs * k₁ : ℕ) := by exact_mod_cast this
          push_cast at h2
          linarith
        have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓp.one_lt
        rw [← Finset.sum_filter]
        calc ∑ m ∈ I.filter (fun m : ℕ => ℓ ∣ m), hWeight c a k₁ r m
            ≤ ∑ m ∈ (Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊).image (fun m' => ℓ * m'), hWeight c a k₁ r m := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm
                rw [Finset.mem_filter] at hm
                have hm1 := hm.1
                obtain ⟨k, rfl⟩ := hm.2
                rw [Finset.mem_image]
                refine ⟨k, ?_, rfl⟩
                rw [hI, Finset.mem_Ioc] at hm1
                rw [Finset.mem_Ioc]
                constructor
                · have h1 : ⌊Mx⌋₊ < ℓ * k := hm1.1
                  have h2 : Mx < (ℓ * k : ℕ) := by
                    have := Nat.lt_floor_add_one Mx
                    have h3 : (⌊Mx⌋₊ : ℝ) + 1 ≤ (ℓ * k : ℕ) := by exact_mod_cast h1
                    linarith
                  push_cast at h2
                  have h4 : Mx / ℓ < k := by rw [div_lt_iff₀ hℓpos]; linarith
                  have : ⌊Mx / ℓ⌋₊ < k := (Nat.floor_lt (by positivity)).mpr h4
                  exact this
                · have h1 : ℓ * k ≤ ⌊2 * Mx⌋₊ := hm1.2
                  have h2 : ((ℓ * k : ℕ) : ℝ) ≤ 2 * Mx := by
                    exact (by exact_mod_cast h1 : ((ℓ * k : ℕ) : ℝ) ≤ ⌊2 * Mx⌋₊).trans (Nat.floor_le (by linarith))
                  push_cast at h2
                  have h4 : (k : ℝ) ≤ 2 * (Mx / ℓ) := by
                    rw [mul_div_assoc', le_div_iff₀ hℓpos]; linarith
                  exact Nat.le_floor h4
              · intro m _ _; exact hnn m
          _ = ∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r (ℓ * m') := by
              apply Finset.sum_image
              intro m1 _ m2 _ he
              exact Nat.eq_of_mul_eq_mul_left hℓp.pos he
          _ ≤ ∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m' / ((ℓ : ℝ) - 1) := by
              apply Finset.sum_le_sum
              intro m' hm'
              rw [Finset.mem_Ioc] at hm'
              exact hmul m' (by omega) ℓ hℓp hℓnd
          _ = _ := by rw [Finset.sum_div]


private lemma p186cu_step (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (Mx x β θ ρ A C Cd : ℝ)
    (hxpos : 0 < x) (hM1 : 1 ≤ Mx) (hβ1 : 0 < x ^ β - 1) (hρx : 1 ≤ x ^ ρ)
    (hthr : x ^ (θ - 2 * ρ) ≤ Mx / x ^ ρ) (hCd0 : 0 ≤ Cd) (hC : 0 ≤ C) (hApos : 0 < A)
    (hW : ∀ M : ℝ, 1 ≤ M →
        |(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m) - A| ≤ 2 * C * M ^ (-(1 : ℝ) / 3))
    (hCd : ∀ t : ℝ, 0 < t → ∑ m ∈ Finset.Ioc ⌊t⌋₊ ⌊2 * t⌋₊, hWeight c a k₁ r m ≤ Cd) :
    ∑ ℓ ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ β < ℓ),
        (∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m') / ((ℓ : ℝ) - 1) ≤
      (A + 2 * C * (x ^ ρ) ^ (-(1 : ℝ) / 3)) * (1 + 1 / (x ^ β - 1)) *
        (∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
        Cd * (1 + 1 / (x ^ β - 1)) *
        (∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ (θ - 2 * ρ) < p), (1 : ℝ) / p) := by
  have hxρ : 0 < x ^ ρ := Real.rpow_pos_of_pos hxpos _
  set Ls := (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ β < ℓ) with hLs
  set Ls2 := (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ (θ - 2 * ρ) < p) with hLs2
  set u1 : ℝ := A + 2 * C * (x ^ ρ) ^ (-(1 : ℝ) / 3) with hu1def
  set Eps : ℝ := 1 + 1 / (x ^ β - 1) with hEpsdef
  have hu1nn : 0 ≤ u1 := by rw [hu1def]; have := Real.rpow_nonneg hxρ.le (-(1 : ℝ) / 3); positivity
  have hEpsnn : 0 ≤ Eps := by
    rw [hEpsdef]; have : 0 < 1 / (x ^ β - 1) := by positivity
    linarith
  have hper : ∀ ℓ ∈ Ls,
      (∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m') / ((ℓ : ℝ) - 1) ≤
        u1 * Eps * (1 / (ℓ : ℝ)) + (if Mx / x ^ ρ < ℓ then Cd * Eps * (1 / (ℓ : ℝ)) else 0) := by
    intro ℓ hℓ
    rw [hLs, Finset.mem_filter] at hℓ
    have hℓp := hℓ.2.1
    have hℓx := hℓ.2.2
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
    have hℓ1 : 0 < (ℓ : ℝ) - 1 := by linarith
    have hinv : 1 / ((ℓ : ℝ) - 1) ≤ Eps * (1 / (ℓ : ℝ)) := by
      have e : 1 / ((ℓ : ℝ) - 1) = 1 / (ℓ : ℝ) * (1 + 1 / ((ℓ : ℝ) - 1)) := by field_simp; ring
      rw [e, mul_comm Eps, hEpsdef]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (one_div_le_one_div_of_le hβ1 (sub_le_sub_right hℓx.le 1))
    by_cases hcase : Mx / x ^ ρ < ℓ
    · rw [if_pos hcase]
      have hS := hCd (Mx / ℓ) (div_pos (by linarith only [hM1]) hℓpos)
      have h1 : (∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m') / ((ℓ : ℝ) - 1) ≤
          Cd * (1 / ((ℓ : ℝ) - 1)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right hS (one_div_nonneg.mpr hℓ1.le)
      have h2 : Cd * (1 / ((ℓ : ℝ) - 1)) ≤ Cd * (Eps * (1 / (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv hCd0
      have h3 : 0 ≤ u1 * Eps * (1 / (ℓ : ℝ)) := mul_nonneg (mul_nonneg hu1nn hEpsnn) (by positivity)
      linarith only [h1, h2, h3]
    · rw [if_neg hcase]
      push Not at hcase
      have ht : x ^ ρ ≤ Mx / ℓ := by
        rw [le_div_iff₀ hℓpos]
        rw [le_div_iff₀ hxρ] at hcase
        linarith
      have ht1 : 1 ≤ Mx / ℓ := by
        have : (1 : ℝ) ≤ x ^ ρ := by linarith
        linarith
      have hS := hW (Mx / ℓ) ht1
      have hpow : (Mx / ℓ) ^ (-(1 : ℝ) / 3) ≤ (x ^ ρ) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos hxρ ht (by norm_num)
      have hS2 : (∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m') ≤ u1 := by
        have := (abs_le.mp hS).2
        have h5 : 2 * C * (Mx / ℓ) ^ (-(1 : ℝ) / 3) ≤ 2 * C * (x ^ ρ) ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
        rw [hu1def]
        linarith
      have h1 : (∑ m' ∈ Finset.Ioc ⌊Mx / ℓ⌋₊ ⌊2 * (Mx / ℓ)⌋₊, hWeight c a k₁ r m') / ((ℓ : ℝ) - 1) ≤
          u1 * (1 / ((ℓ : ℝ) - 1)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right hS2 (one_div_nonneg.mpr hℓ1.le)
      have h2 : u1 * (1 / ((ℓ : ℝ) - 1)) ≤ u1 * (Eps * (1 / (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv hu1nn
      have h3 : 0 ≤ Cd * Eps * (1 / (ℓ : ℝ)) := mul_nonneg (mul_nonneg hCd0 hEpsnn) (by positivity)
      linarith only [h1, h2, h3]
  calc _ ≤ ∑ ℓ ∈ Ls, (u1 * Eps * (1 / (ℓ : ℝ)) + (if Mx / x ^ ρ < ℓ then Cd * Eps * (1 / (ℓ : ℝ)) else 0)) :=
        Finset.sum_le_sum hper
    _ = u1 * Eps * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) +
        ∑ ℓ ∈ Ls, (if Mx / x ^ ρ < ℓ then Cd * Eps * (1 / (ℓ : ℝ)) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ u1 * Eps * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) + Cd * Eps * (∑ ℓ ∈ Ls2, (1 : ℝ) / ℓ) := by
        refine add_le_add le_rfl ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ℓ hℓ
          rw [Finset.mem_filter, hLs, Finset.mem_filter] at hℓ
          rw [hLs2, Finset.mem_filter]
          exact ⟨hℓ.1.1, hℓ.1.2.1, lt_of_le_of_lt hthr hℓ.2⟩
        · intro ℓ _ _
          have : 0 ≤ Cd * Eps := mul_nonneg hCd0 hEpsnn
          positivity
    _ = _ := by ring

private lemma p186cu_lim (A Cd C β δ θ : ℝ) (hApos : 0 < A) (hCd0 : 0 ≤ Cd) (hC : 0 ≤ C) (hβ0 : 0 < β)
    (hβθ : β < θ) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ 0 < θ - 2 * ρ ∧ ∀ᶠ x : ℝ in atTop,
      (A + 2 * C * (x ^ ρ) ^ (-(1 : ℝ) / 3)) * (1 + 1 / (x ^ β - 1)) *
        (∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
        Cd * (1 + 1 / (x ^ β - 1)) *
        (∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ (θ - 2 * ρ) < p), (1 : ℝ) / p)
      < A * (Real.log (θ / β) + δ) := by
  set L : ℝ := Real.log (θ / β) with hL
  set ρ : ℝ := min (θ / 4) (δ * A * θ / (16 * (Cd + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ1 : ρ ≤ θ / 4 := min_le_left _ _
  have hρ2 : ρ ≤ δ * A * θ / (16 * (Cd + 1)) := min_le_right _ _
  have hα : 0 < θ - 2 * ρ := by linarith
  set L₂ : ℝ := Real.log (θ / (θ - 2 * ρ)) with hL₂
  have hL₂le : L₂ ≤ 4 * ρ / θ := by
    have h1 : L₂ ≤ θ / (θ - 2 * ρ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : θ / (θ - 2 * ρ) - 1 = 2 * ρ / (θ - 2 * ρ) := by field_simp; ring
    have h3 : 2 * ρ / (θ - 2 * ρ) ≤ 4 * ρ / θ := by
      rw [div_le_div_iff₀ (by linarith) hθ]; nlinarith
    linarith
  have hlim_lt : A * 1 * L + Cd * 1 * L₂ < A * (L + δ) := by
    have h1 : Cd * L₂ ≤ Cd * (4 * ρ / θ) := mul_le_mul_of_nonneg_left hL₂le hCd0
    have h2 : Cd * (4 * ρ / θ) ≤ δ * A / 4 := by
      have : 4 * ρ / θ ≤ 4 * (δ * A * θ / (16 * (Cd + 1))) / θ := by
        apply div_le_div_of_nonneg_right _ hθ.le
        linarith
      have h3 : Cd * (4 * (δ * A * θ / (16 * (Cd + 1))) / θ) = δ * A / 4 * (Cd / (Cd + 1)) := by
        field_simp; ring
      have h4 : Cd / (Cd + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      calc Cd * (4 * ρ / θ) ≤ Cd * (4 * (δ * A * θ / (16 * (Cd + 1))) / θ) := mul_le_mul_of_nonneg_left this hCd0
        _ = δ * A / 4 * (Cd / (Cd + 1)) := h3
        _ ≤ δ * A / 4 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = δ * A / 4 := by ring
    nlinarith
  -- limits
  have hT1 : Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) atTop (𝓝 L) :=
    ArtinPrimitiveRoots.mertens_prime_reciprocals β θ hβ0 hβθ
  have hT2 : Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ x ^ (θ - 2 * ρ) < p), (1 : ℝ) / p) atTop (𝓝 L₂) :=
    ArtinPrimitiveRoots.mertens_prime_reciprocals (θ - 2 * ρ) θ hα (by linarith)
  have hEps : Tendsto (fun x : ℝ => 1 + 1 / (x ^ β - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x ^ β - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) (tendsto_rpow_atTop hβ0) |>.congr (fun x => by ring)
    have h2 := h1.inv_tendsto_atTop
    have h3 : Tendsto (fun x : ℝ => 1 + (x ^ β - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h2
    rw [add_zero] at h3
    simpa [one_div] using h3
  have hu1 : Tendsto (fun x : ℝ => A + 2 * C * (x ^ ρ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 A) := by
    have h1 : Tendsto (fun x : ℝ => (x ^ ρ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (tendsto_rpow_atTop hρ0)
      convert this using 2
      simp only [Function.comp]
      congr 1; ring
    have h2 := (tendsto_const_nhds (x := A)).add (h1.const_mul (2 * C))
    simpa using h2
  have hF : Tendsto (fun x : ℝ => (A + 2 * C * (x ^ ρ) ^ (-(1 : ℝ) / 3)) * (1 + 1 / (x ^ β - 1)) *
      (∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
      Cd * (1 + 1 / (x ^ β - 1)) *
      (∑ p ∈ (Finset.range (⌊x ^ θ⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ (θ - 2 * ρ) < p), (1 : ℝ) / p))
      atTop (𝓝 (A * 1 * L + Cd * 1 * L₂)) :=
    ((hu1.mul hEps).mul hT1).add ((tendsto_const_nhds.mul hEps).mul hT2)
  exact ⟨ρ, hρ0, hα, hF.eventually (gt_mem_nhds hlim_lt)⟩

private theorem p186cu_Hbad_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        ∑ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
          hWeight c a k₁ r m ≤ (Real.log ((1 / 2 - η) / β) + δ) * (κ * Real.log 2)) := by
  obtain ⟨κ, C, Cd, hκ, hC, hW, hCd, hmul⟩ := p186cu_W c hc a ha hca k₁ hk₁ r hr
  have hθ : 0 < 1 / 2 - η := by linarith
  have hk0 : (0 : ℝ) < 2 * k₁ := by
    have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
    linarith
  have hMt : Tendsto M atTop atTop := by
    have : M = fun x : ℝ => x ^ (1 / 2 - η : ℝ) / (2 * k₁) := funext hM
    rw [this]
    exact (tendsto_rpow_atTop hθ).atTop_div_const hk0
  have hCd0 : 0 ≤ Cd := by
    refine le_trans (Finset.sum_nonneg (fun m _ => ?_)) (hCd 1 one_pos)
    unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  refine ⟨κ, hκ, ?_, ?_⟩
  · intro δ hδ
    have h1 : Tendsto (fun x : ℝ => 2 * C * (M x) ^ (-(1 : ℝ) / 3)) atTop (𝓝 (2 * C * 0)) := by
      apply Tendsto.const_mul
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hMt
      convert this using 2
      simp only [Function.comp]
      congr 1; ring
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (ge_mem_nhds hδ), hMt.eventually_ge_atTop 1] with x hx hM1
    exact le_trans (hW (M x) hM1) hx
  · intro δ hδ
    have hApos : 0 < κ * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hβθ : β < 1 / 2 - η := by linarith
    obtain ⟨ρ, hρ0, hα, hlim⟩ := p186cu_lim (κ * Real.log 2) Cd C β δ (1 / 2 - η) hApos hCd0 hC hβ0 hβθ hθ hδ
    have hnca : (0 : ℝ) < (((c : ℤ) * a).natAbs * k₁ : ℕ) := by
      have : 0 < ((c : ℤ) * a).natAbs * k₁ := by
        apply Nat.mul_pos _ (by omega)
        apply Int.natAbs_pos.mpr
        have : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
        exact mul_ne_zero this ha
      exact_mod_cast this
    filter_upwards [hlim, hMt.eventually_ge_atTop 1,
      (tendsto_rpow_atTop hβ0).eventually_gt_atTop (((c : ℤ) * a).natAbs * k₁ : ℕ),
      (tendsto_rpow_atTop hρ0).eventually_ge_atTop (2 * k₁), eventually_gt_atTop (1 : ℝ)]
      with x hFx hM1 hβx hρx hx1
    have hxpos : 0 < x := by linarith only [hx1]
    have hxρ : 0 < x ^ ρ := Real.rpow_pos_of_pos hxpos _
    have hk : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
    have hMθ : 2 * M x ≤ x ^ (1 / 2 - η : ℝ) := by
      rw [hM x]
      have : (0 : ℝ) < x ^ (1 / 2 - η : ℝ) := Real.rpow_pos_of_pos hxpos _
      rw [show 2 * (x ^ (1 / 2 - η : ℝ) / (2 * k₁)) = x ^ (1 / 2 - η : ℝ) / k₁ by field_simp]
      rw [div_le_iff₀ (by linarith only [hk])]
      nlinarith only [this, hk]
    have hn : 0 < ((c : ℤ) * a).natAbs * k₁ := by exact_mod_cast hnca
    have hcomb := p186cu_comb c a k₁ r (M x) x β (1 / 2 - η) hM1 hxpos hMθ hn (by exact_mod_cast hβx) hmul
    have hβ1 : 0 < x ^ β - 1 := by
      have : (1 : ℝ) ≤ (((c : ℤ) * a).natAbs * k₁ : ℕ) := by exact_mod_cast hn
      linarith only [this, hβx]
    have hthr : x ^ (1 / 2 - η - 2 * ρ) ≤ M x / x ^ ρ := by
      rw [le_div_iff₀ hxρ, hM x]
      have e : x ^ (1 / 2 - η : ℝ) = x ^ (1 / 2 - η - 2 * ρ) * x ^ ρ * x ^ ρ := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
      rw [e, le_div_iff₀ hk0]
      have h0 : 0 < x ^ (1 / 2 - η - 2 * ρ) := Real.rpow_pos_of_pos hxpos _
      nlinarith only [mul_pos h0 hxρ, hρx]
    have hstep := p186cu_step c a k₁ r (M x) x β (1 / 2 - η) ρ (κ * Real.log 2) C Cd hxpos hM1 hβ1
      (by linarith only [hρx, hk]) hthr hCd0 hC hApos hW hCd
    have : (Real.log ((1 / 2 - η) / β) + δ) * (κ * Real.log 2) =
        (κ * Real.log 2) * (Real.log ((1 / 2 - η) / β) + δ) := by ring
    rw [this]
    exact le_trans hcomb (le_trans hstep hFx.le)

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_Hbad (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        ∑ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
          hWeight c a k₁ r m ≤ (Real.log ((1 / 2 - η) / β) + δ) * (κ * Real.log 2)) :=
  p186cu_Hbad_aux c hc a ha hca k₁ hk₁ r hr η hη hη2 M hM β hβ0 hβη
