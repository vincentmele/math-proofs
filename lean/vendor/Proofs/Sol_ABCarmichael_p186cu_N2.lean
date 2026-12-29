/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_N2`, Prove2Me theorem 4f191264-96c9-5b7c-ab4f-082dd2525cbf
  https://prove2.me/theorems/4f191264-96c9-5b7c-ab4f-082dd2525cbf
Submission 40b8605e-236a-48d3-ab7a-95afb5828b1c by vincentmele,
  submitted 2026-12-23 08:00 UTC, accepted 2026-12-23 08:05 UTC.
Statement by vincentmele, published 2026-12-23 07:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_N2`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cu_est
import Theorems.Thm_ABCarmichael_p186cu_zsum
import Theorems.Thm_ABCarmichael_p186cu_bt_n
import Theorems.Thm_ABCarmichael_p186cu_pairs
import Theorems.Thm_ABCarmichael_p186cu_sumell
import Theorems.Thm_ABCarmichael_p186cu_Rlim
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cu_n2_hN (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (η σ x M₀ : ℝ)
    (hM : M₀ = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) (hx1 : 1 ≤ x)
    (hxσ : 2 * k₁ * (2 * c + |(a : ℝ)|) ≤ x ^ σ) (p m n : ℕ) (hp : (p : ℝ) ≤ 2 * x)
    (hm : M₀ < m) (hn : (m : ℤ) * n = (c : ℤ) * p - a) : n ≤ ⌊x ^ (1 / 2 + η + σ)⌋₊ := by
  have hxpos : 0 < x := by linarith
  have hk : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hθpos : 0 < x ^ (1 / 2 - η : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hM0 : 0 < M₀ := by rw [hM]; positivity
  have hnR : (n : ℝ) * m = c * p - a := by
    have : ((m : ℤ) : ℝ) * n = ((c : ℤ) * p - a : ℤ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hn
    push_cast at this
    linarith
  have hF : (n : ℝ) * m ≤ 2 * c * x + |(a : ℝ)| := by
    rw [hnR]
    have h1 : (c : ℝ) * p ≤ c * (2 * x) := mul_le_mul_of_nonneg_left hp (by linarith)
    have h2 : -(a : ℝ) ≤ |(a : ℝ)| := neg_le_abs _
    linarith
  have hnM : (n : ℝ) * M₀ ≤ (n : ℝ) * m := mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _)
  have hxe : x ^ (1 / 2 + η + σ) = x ^ (1 - (1 / 2 - η : ℝ)) * x ^ σ := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  have hxe2 : x ^ (1 - (1 / 2 - η : ℝ)) = x / x ^ (1 / 2 - η : ℝ) := by
    rw [Real.rpow_sub hxpos, Real.rpow_one]
  apply Nat.le_floor
  rw [hxe, hxe2]
  -- n * M₀ ≤ 2 c x + |a| ≤ x (2c + |a|)
  have h3 : (n : ℝ) * M₀ ≤ x * (2 * c + |(a : ℝ)|) := by
    have : 2 * (c : ℝ) * x + |(a : ℝ)| ≤ x * (2 * c + |(a : ℝ)|) := by
      have := abs_nonneg (a : ℝ)
      nlinarith
    linarith
  have h4 : (n : ℝ) * (x ^ (1 / 2 - η : ℝ) / (2 * k₁)) ≤ x * (2 * c + |(a : ℝ)|) := by rw [← hM]; exact h3
  have h5 : (n : ℝ) * x ^ (1 / 2 - η : ℝ) ≤ x * (2 * k₁ * (2 * c + |(a : ℝ)|)) := by
    have hk2 : (0 : ℝ) < 2 * k₁ := by linarith
    have : (n : ℝ) * x ^ (1 / 2 - η : ℝ) = ((n : ℝ) * (x ^ (1 / 2 - η : ℝ) / (2 * k₁))) * (2 * k₁) := by
      field_simp
    rw [this]
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hθpos]
  have h6 : x * (2 * k₁ * (2 * c + |(a : ℝ)|)) ≤ x * x ^ σ := mul_le_mul_of_nonneg_left hxσ hxpos.le
  linarith

private lemma p186cu_Pi2 (x : ℝ) (hx : 2 ≤ x) :
    x / (Real.log x + Real.log 2) ≤
      (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Ici 2) := by
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_Ici] at ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
    · intro t ht
      simp only [Set.mem_Ici] at ht
      exact (Real.log_pos (by linarith)).ne'
  have hi : ∀ u : ℝ, 2 ≤ u → IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rw [Set.uIcc_of_le hu] at ht
    exact ht.1
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact le_trans hx ht.1
  rw [intervalIntegral.integral_interval_sub_left (hi _ (by linarith)) (hi x hx)]
  have hlog2 : Real.log (2 * x) = Real.log x + Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by linarith)]; ring
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hmono : ∫ t in x..(2 * x), 1 / Real.log (2 * x) ≤ ∫ t in x..(2 * x), 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi2
    intro t ht
    have h1 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le h1 (Real.log_le_log (by linarith [ht.1]) ht.2)
  refine le_trans ?_ hmono
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have : (2 * x - x) * (1 / Real.log (2 * x)) = x / Real.log (2 * x) := by ring
  rw [this, hlog2]

private lemma p186cu_swap (c : ℕ) (a : ℤ) (k₁ : ℕ) (I P : Finset ℕ) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) =
      ∑ m ∈ I, (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  simp_rw [Finset.card_filter]
  push_cast
  exact Finset.sum_comm

private theorem p186cu_N2_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (hBT : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) ≤
        (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
          (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ))  := by
  obtain ⟨κ, Cd, C₁, hκ, hCd, hC₁, hI1, hz⟩ :=
    p186cu_zsum c hc a ha hca k₁ hk₁ r hr η hη hη2 M hM β hβ0
  have hA : 0 < κ * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hE0 : 0 ≤ 3 * (k₁.divisors.card : ℝ) * |C| := by positivity
  obtain ⟨σ, δ₂, hσ0, h3σ, hδ₂, hδ₂A, hR⟩ :=
    p186cu_Rlim (κ * Real.log 2) Cd C₁ (3 * (k₁.divisors.card : ℝ) * |C|) η β δ hA hCd hC₁ hE0 hη hη2 hβ0 hβη hδ
  have hσ' : σ < 1 / 2 - η := by linarith
  have hbt := p186cu_bt_n c hc a ha hca k₁ hk₁ r hr η M hBT σ hσ0 h3σ
  have hzσ := hz σ hσ0 hσ'
  have hI2 := hI1 δ₂ hδ₂
  have hest := p186cu_est c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM
  have hθ : 0 < 1 / 2 - η := by linarith
  have hc0 : 0 ≤ 4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ := by
    have hL : 0 < Real.log ((1 / 2 + η) / β) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hβ0]; linarith
    have : 0 < 1 - 2 * η := by linarith
    positivity
  filter_upwards [hR, hbt, hzσ, hI2, hest,
    eventually_ge_atTop (max 2 (|(a : ℝ)| + 1)),
    (tendsto_rpow_atTop hσ0).eventually_ge_atTop (2 * k₁ * (2 * c + |(a : ℝ)|)),
    (tendsto_rpow_atTop hβ0).eventually_gt_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < 1 / 2 + η - σ)).eventually_gt_atTop (0 : ℝ)]
    with x hRx hbtx hzx hIx hestx hx2 hxσ hxβ _
  obtain ⟨hx2', hPi, hlow, -⟩ := hestx
  have hxa : |(a : ℝ)| + 1 ≤ x := le_trans (le_max_right _ _) hx2
  have hx2'' : 2 ≤ x := le_trans (le_max_left _ _) hx2
  have hxpos : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  set P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]) with hP
  set I : Finset ℕ := Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ with hI
  set N' : ℕ := ⌊x ^ (1 / 2 + η + σ)⌋₊ with hN'
  set Ls : Finset ℕ := (Finset.range (N' + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ β < ℓ) with hLsdef
  have hpx : ∀ p ∈ P, x < p ∧ (p : ℝ) ≤ 2 * x := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_Ioc] at hp
    have h1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
    have h3 : (p : ℝ) ≤ ⌊2 * x⌋₊ := by exact_mod_cast hp.1.2
    exact ⟨by linarith, h3.trans (Nat.floor_le (by linarith))⟩
  have hPa : ∀ p ∈ P, a < (c : ℤ) * p := by
    intro p hp
    have h1 := (hpx p hp).1
    have h2 : (p : ℝ) ≤ c * p := by
      have : (1 : ℝ) ≤ c := by exact_mod_cast hc
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have h3 : (a : ℝ) ≤ |(a : ℝ)| := le_abs_self _
    have : (a : ℝ) < ((c : ℤ) * p : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hIpos : ∀ m ∈ I, 1 ≤ m := by
    intro m hm
    rw [hI, Finset.mem_Ioc] at hm
    omega
  have hNn : ∀ p ∈ P, ∀ m ∈ I, ∀ n : ℕ, (m : ℤ) * n = (c : ℤ) * p - a → n ≤ N' := by
    intro p hp m hm n hn
    have hm' := hm
    rw [hI, Finset.mem_Ioc] at hm'
    have hmM : M x < m := by
      have h1 := Nat.lt_floor_add_one (M x)
      have h2 : (⌊M x⌋₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm'.1
      linarith
    exact p186cu_n2_hN c hc a k₁ hk₁ η σ x (M x) (hM x) (by linarith) hxσ p m n (hpx p hp).2 hmM hn
  have hLs : ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ → ℓ ≤ N' → ℓ ∈ Ls := by
    intro ℓ h1 h2 h3
    rw [hLsdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h1, h2⟩
  have hpairs := p186cu_pairs c a P I N' x β hPa hIpos hNn Ls hLs
  set Γ : ℝ := (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) with hΓ
  have hΓ0 : 0 < Γ := by
    have : 0 < 1 / 2 - η - 3 * σ := by linarith
    positivity
  set ζ : ℝ := x ^ (1 - σ) with hζ
  have hζ0 : 0 ≤ ζ := (Real.rpow_pos_of_pos hxpos _).le
  set Zf : ℕ → ℝ := fun n => ((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) with hZf
  set Wf : ℕ → ℝ := fun ℓ => ∑ n ∈ (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n),
      (Zf n + ζ) * hWeight c a k₁ r n with hWf
  have hLsP : ∀ ℓ ∈ Ls, ℓ.Prime ∧ x ^ β < ℓ := by
    intro ℓ hℓ
    rw [hLsdef, Finset.mem_filter] at hℓ
    exact hℓ.2
  have hstep : ∀ ℓ ∈ Ls,
      ∑ n ∈ (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n),
        (((P.filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      Γ * Wf ℓ := by
    intro ℓ hℓ
    rw [hWf]
    simp only
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have := hbtx n hn.1.1 hn.1.2
    rw [mul_assoc] at this
    exact this
  have hβ1 : 0 < x ^ β - 1 := by linarith
  have hAσ : 0 ≤ κ * Real.log 2 + σ := by linarith
  have hW : ∀ ℓ ∈ Ls, Wf ℓ ≤ 1 / ((ℓ : ℝ) - 1) *
      ((x + 1) * (if (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ) then κ * Real.log 2 + σ else Cd) +
        ζ * (C₁ * Real.log x)) := by
    intro ℓ hℓ
    have h := hLsP ℓ hℓ
    exact hzx ℓ h.1 h.2
  have hsum := p186cu_sumell Ls x β (1 / 2 + η - σ) (κ * Real.log 2) σ Cd C₁ ζ (Real.log x) Wf hLsP hβ1
    hAσ hCd hζ0 hC₁ hlx.le hxpos.le hW
  have hsub : ∑ ℓ ∈ Ls.filter (fun ℓ : ℕ => x ^ (1 / 2 + η - σ) < ℓ), (1 : ℝ) / ℓ ≤
      ∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ℓ hℓ
      rw [Finset.mem_filter, hLsdef, Finset.mem_filter] at hℓ
      rw [Finset.mem_filter]
      exact ⟨hℓ.1.1, hℓ.1.2.1, hℓ.2⟩
    · intro ℓ _ _; positivity
  have hT2nn : 0 ≤ (x + 1) * Cd := by positivity
  have hEpsnn : 0 ≤ 1 + 1 / (x ^ β - 1) := by have : 0 < 1 / (x ^ β - 1) := by positivity
                                              linarith
  have hsum' : ∑ ℓ ∈ Ls, Wf ℓ ≤ (1 + 1 / (x ^ β - 1)) *
      (((x + 1) * (κ * Real.log 2 + σ) + ζ * (C₁ * Real.log x)) *
        (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
      (x + 1) * Cd * (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p)) := by
    refine le_trans hsum ?_
    apply mul_le_mul_of_nonneg_left _ hEpsnn
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left hsub hT2nn
  -- N₂ ≤ R
  have hN2R : ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
        ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * (1 + 1 / (x ^ β - 1)) *
        (((x + 1) * (κ * Real.log 2 + σ) + x ^ (1 - σ) * (C₁ * Real.log x)) *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
          (x + 1) * Cd *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p)) := by
    refine le_trans hpairs ?_
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hsum' hΓ0.le
    refine le_trans this (le_of_eq ?_)
    rw [hΓ]; ring
  -- lower bound on N
  have hPi2 := p186cu_Pi2 x hx2''
  have hIlow : κ * Real.log 2 - δ₂ ≤ ∑ m ∈ I, hWeight c a k₁ r m := by
    have := (abs_le.mp hIx).1
    linarith
  have hnl : x / (Real.log x + Real.log 2) * (κ * Real.log 2 - δ₂) -
        (3 * (k₁.divisors.card : ℝ) * |C|) * (x / Real.log x ^ 2) ≤
      ∑ m ∈ I, (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
    have h1 : x / (Real.log x + Real.log 2) * (κ * Real.log 2 - δ₂) ≤
        ((∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t)) *
          ∑ m ∈ I, hWeight c a k₁ r m := by
      apply mul_le_mul hPi2 hIlow (by linarith) (le_trans (by positivity) hPi)
    have h2 : 3 * (k₁.divisors.card : ℝ) * |C| * (x / Real.log x ^ 2) =
        (3 * (k₁.divisors.card : ℝ) * |C|) * (x / Real.log x ^ 2) := rfl
    linarith
  rw [p186cu_swap c a k₁ I P]
  refine le_trans hN2R (le_trans hRx ?_)
  exact mul_le_mul_of_nonneg_left hnl hc0

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_N2 (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (hBT : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) ≤
        (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
          (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ)) :=
  p186cu_N2_aux c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM hBT β hβ0 hβη δ hδ
