import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_11_shifted_sieve_subsets
import Theorems.Thm_L2MinusVanishing_p245j_li_bounds
import Theorems.Thm_L2MinusVanishing_p245j_bracket
import Theorems.Thm_L2MinusVanishing_p245j_abel_upper
import Theorems.Thm_TaoFivePrimes_mawia_reciprocal_sum_bound

open L2MinusVanishing Filter Topology

namespace P245JBad

lemma mem_Qw_iff {w : ℝ} {ℓ : ℕ} : ℓ ∈ Qw w ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) ≤ w := by
  constructor
  · intro h
    unfold Qw primesIcc5 at h
    simp only [Finset.mem_filter, Finset.mem_Icc] at h
    exact ⟨h.2, h.1.1, (Nat.le_floor_iff' (by have := h.1.1; omega)).1 h.1.2⟩
  · rintro ⟨hp, h5, hw⟩
    unfold Qw primesIcc5
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h5, Nat.le_floor hw⟩, hp⟩

lemma VR_nonneg_le (R : Finset ℕ) (hR : ∀ ℓ ∈ R, 5 ≤ ℓ) : 0 ≤ VR R ∧ VR R ≤ 1 := by
  unfold VR
  constructor
  · apply Finset.prod_nonneg
    intro ℓ hℓ
    have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hR ℓ hℓ
    have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  · apply Finset.prod_le_one
    · intro ℓ hℓ
      have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hR ℓ hℓ
      have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    · intro ℓ hℓ
      have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hR ℓ hℓ
      have : 0 ≤ 2 / ((ℓ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      linarith

open Classical in
/-- The count of `𝔅_w` up to `t` is at most `S_{Q_w}(t)`. -/
lemma bcount_le_SR (w t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k ∈ Bw w then (1 : ℝ) else 0)) ≤ (SR t (Qw w) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (((Finset.Icc 0 ⌊t⌋₊).filter fun k => k ∈ Bw w).card) ≤ SR t (Qw w) := by
    unfold SR
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨-, hk2⟩, hkB⟩ := hk
    obtain ⟨hkp, -, hk3, hk4⟩ := hkB
    exact ⟨⟨hkp.one_lt.le, hk2⟩, hkp, hk3, hk4⟩
  exact_mod_cast this

lemma exp_cube_ge {L : ℝ} (hL : 2 ≤ L) : 5 * Real.exp (2 * L) ≤ Real.exp (L ^ 3) := by
  have h1 : Real.exp (L ^ 3) = Real.exp (2 * L) * Real.exp (L ^ 3 - 2 * L) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : L ^ 3 - 2 * L + 1 ≤ Real.exp (L ^ 3 - 2 * L) := Real.add_one_le_exp _
  have h3 : 4 ≤ L ^ 3 - 2 * L := by nlinarith [sq_nonneg L]
  rw [h1]
  have := Real.exp_pos (2 * L)
  nlinarith

lemma sieve_bound (t₁ Cs : ℝ) (T u₁ : ℝ)
    (h411 : ∀ t : ℝ, t₁ ≤ t → ∀ z : ℝ, 5 < z → z ≤ li t / 2 →
      ∀ R : Finset ℕ, (∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < z) →
        |(SR t R : ℝ) - li t / 2 * VR R| ≤
          Cs * (li t / 2 * VR R) *
            (Real.exp (-(Real.log (li t / 2) / Real.log z) / 2 *
                (Real.log (Real.log (li t / 2) / Real.log z) -
                  Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log z))) - Real.log 4 - 2)) +
              1 / Real.log t))
    (hT : ∀ t : ℝ, T ≤ t →
      li t ≤ t / Real.log t * (1 + 1000 / Real.log t) ∧ Real.sqrt t ≤ li t / 2)
    (hu₁ : ∀ u : ℝ, u₁ ≤ u → 1 ≤ Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2)
    (w t : ℝ) (hw5 : 5 ≤ w) (hL2 : 2 ≤ Real.log w)
    (ht₁ : t₁ ≤ Real.exp (Real.log w ^ 3)) (hTT : T ≤ Real.exp (Real.log w ^ 3))
    (hu : u₁ ≤ Real.log w ^ 2 / 4) (ht : Real.exp (Real.log w ^ 3) ≤ t) :
    (SR t (Qw w) : ℝ) ≤ (VR (Qw w) / 2) *
      ((1 + max Cs 0 * (Real.exp (-(Real.log w ^ 2 / 8)) + 1 / Real.log w ^ 3)) *
        (1 + 1000 / Real.log w ^ 3)) * (t / Real.log t) := by
  set L := Real.log w with hLdef
  have hw0 : 0 < w := by linarith
  have hwL : w = Real.exp L := (Real.exp_log hw0).symm
  have hL0 : 0 < L := by linarith
  have hL3pos : 0 < L ^ 3 := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlogt : L ^ 3 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos _) ht
    rwa [Real.log_exp] at this
  have hlogtpos : 0 < Real.log t := by linarith
  have ht₁' : t₁ ≤ t := ht₁.trans ht
  have hT' : T ≤ t := hTT.trans ht
  obtain ⟨hli_up, hsqrt⟩ := hT t hT'
  -- w + 1 ≤ sqrt t
  have hw1 : w + 1 ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    have h1 : (w + 1) ^ 2 ≤ 5 * Real.exp (2 * L) := by
      have : Real.exp (2 * L) = w ^ 2 := by rw [hwL, ← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith
    exact h1.trans ((exp_cube_ge hL2).trans ht)
  have hzli : w + 1 ≤ li t / 2 := hw1.trans hsqrt
  have hR : ∀ ℓ ∈ Qw w, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < w + 1 := by
    intro ℓ hℓ
    obtain ⟨a, b, c⟩ := mem_Qw_iff.1 hℓ
    exact ⟨a, b, by linarith⟩
  have h := h411 t ht₁' (w + 1) (by linarith) hzli (Qw w) hR
  -- lower bound for u
  have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hlis : 0 < li t / 2 := lt_of_lt_of_le hsqrtpos hsqrt
  have hlog_li : L ^ 3 / 2 ≤ Real.log (li t / 2) := by
    have h1 := Real.log_le_log hsqrtpos hsqrt
    rw [Real.log_sqrt ht0.le] at h1
    linarith
  have hlogw1 : Real.log (w + 1) ≤ 2 * L := by
    have : w + 1 ≤ w ^ 2 := by nlinarith
    have := Real.log_le_log (by linarith) this
    rw [Real.log_pow] at this
    simpa using this
  have hlogw1pos : 0 < Real.log (w + 1) := Real.log_pos (by linarith)
  set u := Real.log (li t / 2) / Real.log (w + 1) with hudef
  have hu_lb : L ^ 2 / 4 ≤ u := by
    rw [hudef, le_div_iff₀ hlogw1pos]
    nlinarith [hlogw1, hlog_li, hL0, sq_nonneg L]
  have hupos : 0 < u := by
    have : 0 < L ^ 2 / 4 := by positivity
    linarith
  have hbr := hu₁ u (hu.trans hu_lb)
  have hE : Real.exp (-u / 2 * (Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2)) ≤
      Real.exp (-(L ^ 2 / 8)) := by
    apply Real.exp_le_exp.2
    nlinarith
  have hinv : 1 / Real.log t ≤ 1 / L ^ 3 :=
    one_div_le_one_div_of_le hL3pos hlogt
  have hVR := VR_nonneg_le (Qw w) (fun ℓ hℓ => (mem_Qw_iff.1 hℓ).2.1)
  have hV0 := hVR.1
  have hA : 0 ≤ li t / 2 * VR (Qw w) := mul_nonneg hlis.le hV0
  have hCc : 0 ≤ max Cs 0 := le_max_right _ _
  have habs : (SR t (Qw w) : ℝ) - li t / 2 * VR (Qw w) ≤ max Cs 0 * (li t / 2 * VR (Qw w)) *
      (Real.exp (-u / 2 * (Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2)) + 1 / Real.log t) :=
    le_trans (abs_le.1 h).2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) (by positivity))
  have hS : (SR t (Qw w) : ℝ) ≤ li t / 2 * VR (Qw w) * (1 + max Cs 0 * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3)) := by
    have h2 : max Cs 0 * (li t / 2 * VR (Qw w)) *
        (Real.exp (-u / 2 * (Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2)) + 1 / Real.log t) ≤
        max Cs 0 * (li t / 2 * VR (Qw w)) * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCc hA)
      linarith
    nlinarith
  -- li t upper
  have hli' : li t ≤ t / Real.log t * (1 + 1000 / L ^ 3) := by
    refine hli_up.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 1000 / Real.log t ≤ 1000 / L ^ 3 := div_le_div_of_nonneg_left (by norm_num) hL3pos hlogt
    linarith
  have hfac : 0 ≤ 1 + max Cs 0 * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3) := by positivity
  calc (SR t (Qw w) : ℝ) ≤ li t / 2 * VR (Qw w) * (1 + max Cs 0 * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3)) := hS
    _ = (VR (Qw w) / 2) * (1 + max Cs 0 * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3)) * li t := by ring
    _ ≤ (VR (Qw w) / 2) * (1 + max Cs 0 * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3)) *
          (t / Real.log t * (1 + 1000 / L ^ 3)) :=
        mul_le_mul_of_nonneg_left hli' (by positivity)
    _ = _ := by ring

lemma mertens_le : ∃ Cm : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ) ≤ Real.log (Real.log x) + Cm := by
  set K0 : ℝ := Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) with hK0
  refine ⟨K0 + 4 / Real.log 2 ^ 3, fun x hx => ?_⟩
  have h := (abs_le.1 (TaoFivePrimes.mawia_reciprocal_sum_bound x hx)).2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have : 4 / Real.log x ^ 3 ≤ 4 / Real.log 2 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hl2.le hlx 3)
  linarith

/-- the function whose composition with `log` is `η`. -/
noncomputable def etaL (Cc L : ℝ) : ℝ :=
  (1 + Cc * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3)) * (1 + 1000 / L ^ 3) - 1

lemma etaL_tendsto (Cc : ℝ) : Tendsto (etaL Cc) atTop (𝓝 0) := by
  have h3 : Tendsto (fun L : ℝ => 1 / L ^ 3) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0) : Tendsto (fun L : ℝ => L ^ 3) atTop atTop).inv_tendsto_atTop
    refine this.congr (fun L => ?_)
    simp [one_div]
  have h2 : Tendsto (fun L : ℝ => Real.exp (-(L ^ 2 / 8))) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℝ => L ^ 2 / 8) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num))
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp this
  have h4 : Tendsto (fun L : ℝ => 1000 / L ^ 3) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using h3.const_mul 1000
  have := (((h2.add h3).const_mul Cc).const_add 1).mul (h4.const_add 1) |>.sub_const 1
  have h0 : (1 + Cc * (0 + 0)) * (1 + 0) - 1 = 0 := by ring
  rw [h0] at this
  exact this

end P245JBad

open P245JBad Classical in
theorem solution :
    ∃ (C' w₀' : ℝ) (η : ℝ → ℝ), Tendsto η atTop (𝓝 0) ∧
      ∀ w v : ℝ, w₀' ≤ w → Real.exp (Real.log w ^ 3) ≤ v →
        ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w), (1 : ℝ) / p ≤
          (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log v) + 3 * Real.log (Real.log w) + C' := by
  obtain ⟨t₁, Cs, h411⟩ := lemma_4_11_shifted_sieve_subsets
  obtain ⟨T, hT⟩ := p245j_li_bounds
  obtain ⟨u₁, hu₁⟩ := p245j_bracket
  obtain ⟨Cm, hCm⟩ := mertens_le
  set η : ℝ → ℝ := fun w => etaL (max Cs 0) (Real.log w) with hηdef
  have hη : Tendsto η atTop (𝓝 0) := (etaL_tendsto (max Cs 0)).comp Real.tendsto_log_atTop
  have hev : ∀ᶠ w : ℝ in atTop, 5 ≤ w ∧ 2 ≤ Real.log w ∧
      max t₁ (max T 3) ≤ Real.exp (Real.log w ^ 3) ∧ u₁ ≤ Real.log w ^ 2 / 4 ∧ η w < 1 := by
    refine (eventually_ge_atTop 5).and ?_
    refine ((Real.tendsto_log_atTop.eventually_ge_atTop 2)).and ?_
    refine ((Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp
      Real.tendsto_log_atTop)).eventually_ge_atTop _).and ?_
    refine ((((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp Real.tendsto_log_atTop).atTop_div_const
      (by norm_num : (0:ℝ) < 4)).eventually_ge_atTop u₁).and ?_
    exact hη.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨w₀', hw₀'⟩ := eventually_atTop.1 hev
  refine ⟨Cm + 1, w₀', η, hη, ?_⟩
  intro w v hw hv
  obtain ⟨hw5, hL2, hmax, hu, hηlt⟩ := hw₀' w hw
  set L := Real.log w with hLdef
  have hL0 : 0 < L := by linarith
  set a := Real.exp (L ^ 3) with hadef
  have ht₁ : t₁ ≤ a := (le_max_left _ _).trans hmax
  have hTa : T ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
  have ha3 : 3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
  have hL3 : 0 < L ^ 3 := by positivity
  have hloga : Real.log a = L ^ 3 := Real.log_exp _
  have hlogv : L ^ 3 ≤ Real.log v := by
    have := Real.log_le_log (by positivity) hv; rwa [hloga] at this
  have hL1 : 1 ≤ L := by linarith
  have hL31 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  set Cc := max Cs 0 with hCcdef
  set Kf : ℝ := (1 + Cc * (Real.exp (-(L ^ 2 / 8)) + 1 / L ^ 3)) * (1 + 1000 / L ^ 3) with hKf
  have hKf_eq : Kf = 1 + η w := by simp [hηdef, etaL, hKf, hLdef]
  have hVR := VR_nonneg_le (Qw w) (fun ℓ hℓ => (mem_Qw_iff.1 hℓ).2.1)
  have hKf0 : 0 ≤ Kf := by rw [hKf]; positivity
  set K : ℝ := VR (Qw w) / 2 * Kf with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith [hVR.1]) hKf0
  have hK1 : K ≤ 1 := by
    have : Kf ≤ 2 := by rw [hKf_eq]; linarith
    calc K = VR (Qw w) / 2 * Kf := rfl
      _ ≤ 1 / 2 * 2 := by
        apply mul_le_mul (by linarith [hVR.2]) this hKf0 (by norm_num)
      _ = 1 := by norm_num
  -- the counting bound
  set c : ℕ → ℝ := fun k => if k ∈ Bw w then 1 else 0 with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; split_ifs <;> norm_num
  have hcF : ∀ t : ℝ, a ≤ t → t ≤ v → ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ K * t / Real.log t := by
    intro t hat htv
    have h1 := bcount_le_SR w t
    have h2 := sieve_bound t₁ Cs T u₁ h411 hT hu₁ w t hw5 hL2 ht₁ hTa hu hat
    calc ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ (SR t (Qw w) : ℝ) := h1
      _ ≤ VR (Qw w) / 2 * Kf * (t / Real.log t) := h2
      _ = K * t / Real.log t := by rw [hK]; ring
  have habel := p245j_abel_upper c hc0 K a v hK0 ha3 hv hcF
  -- split the sum at ⌊a⌋
  have hfa : ⌊a⌋₊ ≤ ⌊v⌋₊ := Nat.floor_le_floor hv
  have hsplit : ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w), (1 : ℝ) / p =
      ∑ k ∈ Finset.Ioc 0 ⌊a⌋₊, c k / (k : ℝ) + ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊v⌋₊, c k / (k : ℝ) := by
    rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfa, Finset.sum_filter]
    have : Finset.Icc 1 ⌊v⌋₊ = Finset.Ioc 0 ⌊v⌋₊ := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [this]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hc]; split_ifs <;> simp
  have hfirst : ∑ k ∈ Finset.Ioc 0 ⌊a⌋₊, c k / (k : ℝ) ≤ 3 * Real.log L + Cm := by
    have h1 : ∑ k ∈ Finset.Ioc 0 ⌊a⌋₊, c k / (k : ℝ) ≤ ∑ p ∈ Nat.primesLE ⌊a⌋₊, 1 / (p : ℝ) := by
      have : ∑ k ∈ Finset.Ioc 0 ⌊a⌋₊, c k / (k : ℝ) =
          ∑ k ∈ (Finset.Ioc 0 ⌊a⌋₊).filter (fun p : ℕ => p ∈ Bw w), (1 : ℝ) / k := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        simp only [hc]; split_ifs <;> simp
      rw [this]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
        exact Nat.mem_primesLE.2 ⟨hk.1.2, hk.2.1⟩
      · intro k _ _; positivity
    have h2 := hCm a (by linarith)
    have h3 : Real.log (Real.log a) = 3 * Real.log L := by
      rw [hloga, Real.log_pow]; norm_num
    linarith
  have hlogloga : Real.log (Real.log a) = 3 * Real.log L := by
    rw [hloga, Real.log_pow]; norm_num
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogv1 : 1 ≤ Real.log v := le_trans hL31 hlogv
  have hKlv : K / Real.log v ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  rw [hsplit]
  have hmain : K * (Real.log (Real.log v) - Real.log (Real.log a)) ≤ K * Real.log (Real.log v) := by
    apply mul_le_mul_of_nonneg_left _ hK0
    have : 0 ≤ Real.log (Real.log a) := by rw [hlogloga]; linarith
    linarith
  have hKeq : K * Real.log (Real.log v) = (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log v) := by
    rw [hK, hKf_eq]; ring
  linarith
