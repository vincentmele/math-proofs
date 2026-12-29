/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.supply_in_class`, Prove2Me theorem fda544bf-1f94-5882-b806-eacd329cc49d
  https://prove2.me/theorems/fda544bf-1f94-5882-b806-eacd329cc49d
Submission 49211007-9cb4-4fcf-a4dd-7f7fdddb29a7 by vincentmele,
  submitted 2026-12-23 07:20 UTC, accepted 2026-12-23 08:05 UTC.
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_supply_in_class`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ArtinSieve
import Theorems.Thm_ArtinPrimitiveRoots_bombieri_vinogradov
import Theorems.Thm_ABCarmichael_p186ct_bt
import Theorems.Thm_ABCarmichael_p186cu_main
import Theorems.Thm_ABCarmichael_p186cu_N1
import Theorems.Thm_ABCarmichael_p186cu_N2
import Theorems.Thm_ABCarmichael_p186cs_split
import Theorems.Thm_ABCarmichael_p186cs_tau
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cs_L_small (β : ℝ) (hβ : beta0 < β) :
    5 * Real.log (1 / (2 * β)) < 1 := by
  have h0 : 0 < Real.exp (-(1 / 5 : ℝ)) := Real.exp_pos _
  have hβ' : Real.exp (-(1 / 5 : ℝ)) < 2 * β := by
    unfold beta0 at hβ; linarith
  have hb : 0 < 2 * β := by linarith
  have h1 : 1 / (2 * β) < Real.exp (1 / 5 : ℝ) := by
    rw [div_lt_iff₀ hb]
    have : Real.exp (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 5 : ℝ)]
  have h2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr h1
  linarith

private lemma p186cu_eta (β : ℝ) (hβ : beta0 < β) (hβ1 : β < 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ β + η < 1 / 2 ∧
      Real.log ((1 / 2 - η) / β) + 4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) < 1 := by
  have hβ0 : 0 < β := by
    have : 0 < beta0 := by unfold beta0; positivity
    linarith
  set f : ℝ → ℝ := fun η => Real.log ((1 / 2 - η) / β) + 4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β)
    with hf
  have hcont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun η : ℝ => Real.log ((1 / 2 - η) / β)) 0 := by
      apply ContinuousAt.log
      · exact (continuousAt_const.sub continuousAt_id).div_const _
      · simp; positivity
    have h2 : ContinuousAt (fun η : ℝ => 4 / (1 - 2 * η)) 0 := by
      apply continuousAt_const.div
      · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      · norm_num
    have h3 : ContinuousAt (fun η : ℝ => Real.log ((1 / 2 + η) / β)) 0 := by
      apply ContinuousAt.log
      · exact (continuousAt_const.add continuousAt_id).div_const _
      · simp; positivity
    exact h1.add (h2.mul h3)
  have hf0 : f 0 < 1 := by
    have := p186cs_L_small β hβ
    have e : (1 / 2 - 0 : ℝ) / β = 1 / (2 * β) := by field_simp; ring
    have e2 : (1 / 2 + 0 : ℝ) / β = 1 / (2 * β) := by field_simp; ring
    have e3 : (4 : ℝ) / (1 - 2 * 0) = 4 := by norm_num
    simp only [hf, e, e2, e3]
    linarith
  have hev := hcont.eventually (eventually_lt_nhds hf0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (ε / 2) ((1 / 2 - β) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
  · have := min_le_right (ε / 2) ((1 / 2 - β) / 2); linarith
  · apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by linarith))]
    have := min_le_left (ε / 2) ((1 / 2 - β) / 2); linarith

private lemma p186cu_supply_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (β : ℝ) (hβ : beta0 < β)
    (hβ1 : β < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) ≤
      ((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
        (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β)).card : ℕ) := by
  have hβ0 : 0 < β := by
    have : 0 < beta0 := by unfold beta0; positivity
    linarith
  obtain ⟨η, hη, hβη, hfη⟩ := p186cu_eta β hβ hβ1
  obtain ⟨C, hC⟩ := ArtinPrimitiveRoots.bombieri_vinogradov 2 (η / 2) (by norm_num) (by linarith)
  have hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)) := fun Y hY v hv => hC Y hY v hv
  have hη2 : η < 1 / 2 := by linarith
  set M : ℝ → ℝ := fun x => x ^ (1 / 2 - η : ℝ) / (2 * k₁) with hMdef
  have hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁) := fun x => rfl
  obtain ⟨c₀, hc₀, hmain⟩ := p186cu_main c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM
  set g : ℝ := 1 - (Real.log ((1 / 2 - η) / β) + 4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β)) with hg
  have hgpos : 0 < g := by rw [hg]; linarith
  have hδ : 0 < g / 4 := by linarith
  have hN1 := p186cu_N1 c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM β hβ0 hβη (g / 4) hδ
  have hN2 := p186cu_N2 c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM p186ct_bt β hβ0 hβη (g / 4) hδ
  have hδ' : 0 < g / 2 * c₀ := by positivity
  have htau := p186cs_tau c hc a r k₁ M β (g / 2 * c₀) ε hδ' hε
  filter_upwards [hmain, hN1, hN2, htau, eventually_gt_atTop (1 : ℝ)] with x hm h1 h2 ht hx1
  apply ht
  have hsp := p186cs_split c hc a r k₁ M β x
  set N : ℝ := ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) with hN
  set Ns : ℝ := ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) with hNs
  have hxpos : 0 < x := by linarith
  have hlam : 0 < Real.log x := Real.log_pos hx1
  have hc0 : c₀ * x / Real.log x ≤ N := hm
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hc0
  have hNge : g / 2 * N ≤ Ns := by
    rw [hg] at h1 h2 ⊢
    nlinarith
  have : g / 2 * (c₀ * x / Real.log x) ≤ g / 2 * N :=
    mul_le_mul_of_nonneg_left hc0 (by linarith)
  calc g / 2 * c₀ * x / Real.log x = g / 2 * (c₀ * x / Real.log x) := by ring
    _ ≤ _ := this.trans hNge

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_supply_in_class (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (β : ℝ) (hβ : beta0 < β)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) ≤
      ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) := by
  have hb0 : beta0 ≤ 5 / 12 := by
    unfold beta0
    have h : (1 : ℝ) + 1 / 5 ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    have h2 : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-(1 / 5 : ℝ))
    nlinarith
  set β' : ℝ := min β (9 / 20) with hβ'
  have hβ'1 : beta0 < β' := lt_min hβ (by linarith)
  have hβ'2 : β' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hβ'3 : β' ≤ β := min_le_left _ _
  filter_upwards [p186cu_supply_aux c hc a ha hca k₁ hk₁ r hr β' hβ'1 hβ'2 ε hε,
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  refine hx.trans ?_
  have hxpos : 0 < x := by linarith
  have hfin : {p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.Finite := by
    refine (Finset.finite_toSet (Finset.range (⌊2 * x⌋₊ + 1))).subset ?_
    intro p hp
    obtain ⟨_, _, hp2, _⟩ := hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have := (Nat.le_floor_iff (by positivity)).mpr hp2
    omega
  rw [← Set.ncard_coe_finset]
  have hsub : ((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
        (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β')) : Set ℕ) ⊆
      {p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β} := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨⟨hp1, hp2⟩, hpp, hpr⟩, hq⟩ := hp
    refine ⟨hpp, (Nat.floor_lt hxpos.le).mp hp1, (Nat.le_floor_iff (by positivity)).mp hp2, hpr, ?_⟩
    intro q hqq
    exact (hq q hqq).trans (Real.rpow_le_rpow_of_exponent_le hx1.le hβ'3)
  exact_mod_cast Set.ncard_le_ncard hsub hfin
