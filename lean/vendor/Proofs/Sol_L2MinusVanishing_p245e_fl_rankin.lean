/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_rankin`, Prove2Me theorem 708462d5-deab-5bae-8ec5-9ce3e35b8804
  https://prove2.me/theorems/708462d5-deab-5bae-8ec5-9ce3e35b8804
Submission ceb13663-ecf3-4f14-b4f7-3ea5cb36691a by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_rankin`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open ArithmeticFunction Finset L2MinusVanishing

namespace P245Ek

private lemma exp_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp t - 1 ≤ Real.exp 1 * t := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
  have h4 : 0 < Real.exp t := Real.exp_pos t
  nlinarith

private lemma sum_divisors_prodPrimeFactors (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (h : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ Q, p).divisors, ∏ p ∈ d.primeFactors, h p = ∏ p ∈ Q, (1 + h p) := by
  have hsq : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hpq)
  have hmult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors h
  have key := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_add_of_squarefree hmult hsq
  rw [Nat.primeFactors_prod hQ] at key
  have e1 : ∀ p ∈ Q, (ArithmeticFunction.prodPrimeFactors h) p = h p := by
    intro p hp
    rw [ArithmeticFunction.prodPrimeFactors_apply (hQ p hp).ne_zero, (hQ p hp).primeFactors,
      Finset.prod_singleton]
  have e2 : ∀ d ∈ (∏ p ∈ Q, p).divisors, (ArithmeticFunction.prodPrimeFactors h) d =
      ∏ p ∈ d.primeFactors, h p := by
    intro d hd
    have : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    exact ArithmeticFunction.prodPrimeFactors_apply this
  rw [Finset.prod_congr rfl fun p hp => by rw [e1 p hp]] at key
  rw [key]
  exact Finset.sum_congr rfl fun d hd => (e2 d hd).symm

private lemma pfac (ω : ℕ → ℝ) (A₁ : ℝ) (hA₁ : 1 ≤ A₁) (hΩ : Omega1 ω A₁) {p : ℕ} (hp : p.Prime) :
    0 ≤ ω p ∧ 0 < (p : ℝ) - ω p ∧ 0 < 1 - ω p / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨h1, h2⟩ := hΩ p hp
  have hA0 : 0 < 1 / A₁ := by positivity
  have hω : 0 ≤ ω p := by
    have := mul_nonneg h1 hp0.le
    rwa [div_mul_cancel₀ _ hp0.ne'] at this
  have h3 : 0 < 1 - ω p / p := by linarith
  refine ⟨hω, ?_, h3⟩
  have : (p : ℝ) - ω p = p * (1 - ω p / p) := by field_simp
  rw [this]; positivity

private lemma factor_split' (ω : ℕ → ℝ) (A₁ : ℝ) (hA₁ : 1 ≤ A₁) (hΩ : Omega1 ω A₁) {p : ℕ} (hp : p.Prime) (e : ℝ) :
    1 + ω p / ((p : ℝ) - ω p) * (p : ℝ) ^ e =
      (1 - ω p / p)⁻¹ * (1 + ω p / p * ((p : ℝ) ^ e - 1)) := by
  obtain ⟨h0, h1, h2⟩ := pfac ω A₁ hA₁ hΩ hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  field_simp
  ring

private lemma rankin_main (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (ω : ℕ → ℝ) (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (z y : ℝ) (hz : 2 ≤ z)
    (hQz : ∀ p ∈ Q, (p : ℝ) < z) (hy : z ^ (2 * (Real.exp 1 * (κ + A₂ / Real.log 2) + 1)) ≤ y) :
    (1 / 2 : ℝ) * ∏ p ∈ Q, (1 - ω p / p)⁻¹ ≤
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0 := by
  classical
  set P := ∏ p ∈ Q, p with hP
  set B₀ := κ + A₂ / Real.log 2 with hB₀
  set Y := 2 * (Real.exp 1 * B₀ + 1) with hY
  have hsq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hpq)
  have hz0 : 0 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < B₀ := by positivity
  set ε := 1 / Real.log z with hε
  have hε0 : 0 < ε := by positivity
  have hεlz : ε * Real.log z = 1 := by rw [hε]; field_simp
  have hεle : ε ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hl2 (Real.log_le_log (by norm_num) hz)
  set T := ∏ p ∈ Q, (1 - ω p / p)⁻¹ with hT
  have hp2 : ∀ p ∈ Q, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hQ p hp).two_le
  have hTe : ∀ p ∈ Q, 1 + ω p / ((p : ℝ) - ω p) = (1 - ω p / p)⁻¹ := by
    intro p hp
    obtain ⟨h0, h1, h2⟩ := pfac ω A₁ hA₁ hΩ1 (hQ p hp)
    have hp0 : (0 : ℝ) < p := by have := hp2 p hp; linarith
    field_simp
    ring
  have hT0 : 0 < T := Finset.prod_pos fun p hp => by
    obtain ⟨h0, h1, h2⟩ := pfac ω A₁ hA₁ hΩ1 (hQ p hp); positivity
  set f : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, ω p / ((p : ℝ) - ω p) with hf
  set F : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (ω p / ((p : ℝ) - ω p) * (p : ℝ) ^ ε) with hF
  have hsumf : ∑ d ∈ P.divisors, f d = T := by
    rw [hT]
    have := sum_divisors_prodPrimeFactors Q hQ (fun p => ω p / ((p : ℝ) - ω p))
    rw [show (∑ d ∈ P.divisors, f d) = ∑ d ∈ (∏ p ∈ Q, p).divisors, ∏ p ∈ d.primeFactors, ω p / ((p : ℝ) - ω p) from rfl, this]
    exact Finset.prod_congr rfl hTe
  have hsumF : ∑ d ∈ P.divisors, F d = ∏ p ∈ Q, (1 + ω p / ((p : ℝ) - ω p) * (p : ℝ) ^ ε) :=
    sum_divisors_prodPrimeFactors Q hQ (fun p => ω p / ((p : ℝ) - ω p) * (p : ℝ) ^ ε)
  have hgp : ∀ p : ℕ, p.Prime → 0 ≤ ω p / ((p : ℝ) - ω p) := by
    intro p hp
    obtain ⟨h0, h1, h2⟩ := pfac ω A₁ hA₁ hΩ1 hp
    positivity
  have hf0 : ∀ d, 0 ≤ f d := fun d =>
    Finset.prod_nonneg fun p hp => hgp p (Nat.prime_of_mem_primeFactors hp)
  have hF0 : ∀ d, 0 ≤ F d := fun d =>
    Finset.prod_nonneg fun p hp => mul_nonneg (hgp p (Nat.prime_of_mem_primeFactors hp))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hy0 : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hz0 _) hy
  set c := y ^ (ε / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hy0 _
  have hc1 : Real.exp (Y / 2) ≤ c := by
    have h1 : (z ^ Y) ^ (ε / 2) ≤ y ^ (ε / 2) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hz0 _).le hy (by positivity)
    have h2 : (z ^ Y) ^ (ε / 2) = Real.exp (Y / 2) := by
      rw [← Real.rpow_mul hz0.le, Real.rpow_def_of_pos hz0]
      have : Real.log z * (Y * (ε / 2)) = Y / 2 * (ε * Real.log z) := by ring
      rw [this, hεlz, mul_one]
    linarith
  have htail : ∀ d ∈ P.divisors, ¬ ((d : ℝ) ^ 2 ≤ y) → c * f d ≤ F d := by
    intro d hd hnot
    have hdP : d ∣ P := (Nat.mem_divisors.1 hd).1
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hdP hsq
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hdsq.ne_zero.bot_lt
    have hFf : F d = f d * (d : ℝ) ^ ε := by
      have e1 : (d : ℝ) ^ ε = ∏ p ∈ d.primeFactors, (p : ℝ) ^ ε := by
        rw [Real.finset_prod_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
        congr 1
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hdsq]
        push_cast; rfl
      rw [e1, hF, hf]
      simp only
      rw [← Finset.prod_mul_distrib]
    have hcd : c ≤ (d : ℝ) ^ ε := by
      have h1 : y ^ (ε / 2) ≤ ((d : ℝ) ^ 2) ^ (ε / 2) :=
        Real.rpow_le_rpow hy0.le (le_of_lt (not_le.1 hnot)) (by positivity)
      have h2 : ((d : ℝ) ^ 2) ^ (ε / 2) = (d : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        congr 1
        push_cast; ring
      linarith
    rw [hFf, mul_comm c]
    exact mul_le_mul_of_nonneg_left hcd (hf0 d)
  have hKbound : ∏ p ∈ Q, (1 + ω p / ((p : ℝ) - ω p) * (p : ℝ) ^ ε) ≤
      T * Real.exp (Real.exp 1 * B₀) := by
    have e1 : ∏ p ∈ Q, (1 + ω p / ((p : ℝ) - ω p) * (p : ℝ) ^ ε) =
        T * ∏ p ∈ Q, (1 + ω p / p * ((p : ℝ) ^ ε - 1)) := by
      rw [hT, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => factor_split' ω A₁ hA₁ hΩ1 (hQ p hp) ε
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hT0.le
    have hωp : ∀ p ∈ Q, 0 ≤ ω p / p := fun p hp => (hΩ1 p (hQ p hp)).1
    calc ∏ p ∈ Q, (1 + ω p / p * ((p : ℝ) ^ ε - 1)) ≤ ∏ p ∈ Q, Real.exp (ω p / p * ((p : ℝ) ^ ε - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by have := hp2 p hp; linarith) hε0.le
            have := mul_nonneg (hωp p hp) (sub_nonneg.2 this)
            linarith
          · intro p hp
            have := Real.add_one_le_exp (ω p / p * ((p : ℝ) ^ ε - 1))
            linarith
      _ = Real.exp (∑ p ∈ Q, ω p / p * ((p : ℝ) ^ ε - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.exp 1 * B₀) := by
          apply Real.exp_le_exp.2
          have hterm : ∀ p ∈ Q, ω p / p * ((p : ℝ) ^ ε - 1) ≤ Real.exp 1 * ε * (ω p * Real.log p / p) := by
            intro p hp
            have hp0 : (0 : ℝ) < p := by have := hp2 p hp; linarith
            have hlp : Real.log p < Real.log z := Real.log_lt_log hp0 (hQz p hp)
            have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by have := hp2 p hp; linarith)
            have ht1 : ε * Real.log p ≤ 1 := by nlinarith
            have h := exp_sub_one_le (mul_nonneg hε0.le hlp0) ht1
            have hpe : (p : ℝ) ^ ε = Real.exp (ε * Real.log p) := by
              rw [Real.rpow_def_of_pos hp0, mul_comm]
            rw [hpe]
            calc ω p / p * (Real.exp (ε * Real.log p) - 1) ≤ ω p / p * (Real.exp 1 * (ε * Real.log p)) :=
                  mul_le_mul_of_nonneg_left h (hωp p hp)
              _ = Real.exp 1 * ε * (ω p * Real.log p / p) := by ring
          have hsumΩ : ∑ p ∈ Q, ω p * Real.log p / p ≤ κ * Real.log z + A₂ := by
            have h := hΩ2 2 z le_rfl hz
            have hlog : Real.log (z / 2) ≤ Real.log z := Real.log_le_log (by positivity) (by linarith)
            refine le_trans ?_ (h.trans (by nlinarith))
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨Nat.lt_ceil.2 (hQz p hp), hQ p hp, hp2 p hp, hQz p hp⟩
            · intro p hp _
              simp only [Finset.mem_filter] at hp
              have hpp := hp.2.1
              obtain ⟨h0, _, _⟩ := pfac ω A₁ hA₁ hΩ1 hpp
              have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
              positivity
          calc ∑ p ∈ Q, ω p / p * ((p : ℝ) ^ ε - 1) ≤ ∑ p ∈ Q, Real.exp 1 * ε * (ω p * Real.log p / p) :=
                Finset.sum_le_sum hterm
            _ = Real.exp 1 * ε * ∑ p ∈ Q, ω p * Real.log p / p := by rw [Finset.mul_sum]
            _ ≤ Real.exp 1 * ε * (κ * Real.log z + A₂) :=
                mul_le_mul_of_nonneg_left hsumΩ (by positivity)
            _ = Real.exp 1 * (κ + ε * A₂) := by
                have : ε * (κ * Real.log z + A₂) = κ + ε * A₂ := by nlinarith [hεlz]
                rw [mul_assoc, this]
            _ ≤ Real.exp 1 * B₀ := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
                rw [hB₀]
                have : ε * A₂ ≤ 1 / Real.log 2 * A₂ := mul_le_mul_of_nonneg_right hεle (by linarith)
                have e : 1 / Real.log 2 * A₂ = A₂ / Real.log 2 := by ring
                linarith
  have hnum : Real.exp (Real.exp 1 * B₀) * Real.exp (-(Y / 2)) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have : Real.exp 1 * B₀ + -(Y / 2) = -1 := by rw [hY]; ring
    rw [this, Real.exp_neg]
    have h1 := Real.exp_one_gt_d9
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith
    rw [one_div]
    exact inv_anti₀ (by norm_num) this
  have hexp8 : 1 / c ≤ Real.exp (-(Y / 2)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hc1
  have hsplit : ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then f d else 0) =
      ∑ d ∈ P.divisors, f d - ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then 0 else f d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have htailsum : ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then 0 else f d) ≤
      (1 / c) * ∑ d ∈ P.divisors, F d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    split_ifs with h
    · exact mul_nonneg (one_div_nonneg.2 hc0.le) (hF0 d)
    · have := htail d hd h
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc0]
      linarith
  show (1 / 2 : ℝ) * T ≤ ∑ d ∈ P.divisors, (if (d : ℝ) ^ 2 ≤ y then f d else 0)
  rw [hsplit, hsumf]
  have hFT : ∑ d ∈ P.divisors, F d ≤ T * Real.exp (Real.exp 1 * B₀) := by
    rw [hsumF]; exact hKbound
  have hfin : (1 / c) * ∑ d ∈ P.divisors, F d ≤ (1 / 2) * T := by
    calc (1 / c) * ∑ d ∈ P.divisors, F d ≤ Real.exp (-(Y / 2)) * (T * Real.exp (Real.exp 1 * B₀)) :=
          mul_le_mul hexp8 hFT (Finset.sum_nonneg fun d _ => hF0 d) (Real.exp_pos _).le
      _ = T * (Real.exp (Real.exp 1 * B₀) * Real.exp (-(Y / 2))) := by ring
      _ ≤ T * (1 / 2) := mul_le_mul_of_nonneg_left hnum hT0.le
      _ = (1 / 2) * T := by ring
  linarith

end P245Ek

open P245Ek in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_rankin (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ ω : ℕ → ℝ, Omega1 ω A₁ → Omega2 ω κ A₂ → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime) → ∀ z y : ℝ, 2 ≤ z → (∀ p ∈ Q, (p : ℝ) < z) → z ^ Y ≤ y →
      (1 / 2 : ℝ) * ∏ p ∈ Q, (1 - ω p / p)⁻¹ ≤
        ∑ l ∈ (∏ p ∈ Q, p).divisors,
          if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < κ + A₂ / Real.log 2 := by positivity
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine ⟨2 * (Real.exp 1 * (κ + A₂ / Real.log 2) + 1), ?_, ?_⟩
  · nlinarith
  · intro ω hΩ1 hΩ2 Q hQ z y hz hQz hy
    exact rankin_main κ A₁ A₂ hκ hA₁ hA₂ ω hΩ1 hΩ2 Q hQ z y hz hQz hy
