import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_9_rankin_upper

open L2MinusVanishing Filter Topology

namespace P245KStep1

lemma tendsto_Lx : Tendsto Lx atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma ev_x {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → P (Lx x) :=
  eventually_atTop.1 (tendsto_Lx.eventually h)

lemma log_x_eq {x : ℝ} (hx : 1 < x) : Real.log x = Real.exp (Lx x) := by
  have : 0 < Real.log x := Real.log_pos hx
  unfold Lx; rw [Real.exp_log this]

/-- Counting multiples. -/
lemma card_dvd_le (N d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) ≤ (N : ℝ) / d := by
  have h : ((Finset.Icc 1 N).filter (fun n : ℕ => d ∣ n)).card = N / d := by
    have e : Finset.Icc 1 N = Finset.Ioc 0 N := by ext; simp; omega
    rw [e]; exact Nat.Ioc_filter_dvd_card_eq_div N d
  rw [h]; exact Nat.cast_div_le

lemma card_dvd_succ_le (N d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => d ∣ n + 1)).card : ℝ) ≤ ((N : ℝ) + 1) / d := by
  have h1 : ((Finset.Icc 1 N).filter (fun n : ℕ => d ∣ n + 1)).card ≤
      ((Finset.Ioc 0 (N + 1)).filter (fun n : ℕ => d ∣ n)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n + 1)
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    · intro a _ b _ h; simpa using h
  have h2 := Nat.Ioc_filter_dvd_card_eq_div (N + 1) d
  have h3 : ((Finset.Icc 1 N).filter (fun n : ℕ => d ∣ n + 1)).card ≤ (N + 1) / d := h2 ▸ h1
  calc (((Finset.Icc 1 N).filter (fun n : ℕ => d ∣ n + 1)).card : ℝ) ≤ (((N + 1) / d : ℕ) : ℝ) :=
        by exact_mod_cast h3
    _ ≤ (((N + 1 : ℕ) : ℝ)) / d := Nat.cast_div_le
    _ = ((N : ℝ) + 1) / d := by push_cast; ring

end P245KStep1

open P245KStep1 in
open Classical in
theorem solution :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ x ^ (1 / 4 : ℝ) < d ∧
          (Pplus d : ℝ) ≤ T1 x)).card : ℝ) ≤ x * Real.exp (-(Lx x ^ 3) / 5) := by
  obtain ⟨z₀, hz₀⟩ := lemma_4_9_rankin_upper
  -- conditions on L
  have hev : ∀ᶠ L : ℝ in atTop, 30 ≤ L ∧ z₀ ≤ Real.exp (Real.exp L / L ^ 3) := by
    refine (eventually_ge_atTop 30).and ?_
    have h1 : Tendsto (fun L : ℝ => Real.exp L / L ^ 3) atTop atTop := Real.tendsto_exp_div_pow_atTop 3
    exact (Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop z₀
  obtain ⟨x₁, hx₁⟩ := ev_x hev
  refine ⟨max x₁ (Real.exp (Real.exp 30)), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : Real.exp (Real.exp 30) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hL30, hzT⟩ := hx₁ x hx1
  set L := Lx x with hLdef
  have hxpos : 1 < x := by
    have : (1:ℝ) < Real.exp (Real.exp 30) := Real.one_lt_exp_iff.2 (Real.exp_pos 30)
    linarith
  have hlogx : Real.log x = Real.exp L := log_x_eq hxpos
  have hL0 : 0 < L := by linarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hx0 : 0 < x := by linarith
  -- T1 as an exponential
  have hT1 : T1 x = Real.exp (Real.exp L / L ^ 3) := by
    unfold T1
    rw [Real.rpow_def_of_pos hx0, ← hlogx]
    congr 1; rw [← hLdef]; ring
  have hlogT : Real.log (T1 x) = Real.exp L / L ^ 3 := by rw [hT1, Real.log_exp]
  have hY : Real.log (x ^ (1 / 4 : ℝ)) = Real.exp L / 4 := by
    rw [Real.log_rpow hx0, hlogx]; ring
  have hlogT_pos : 0 < Real.exp L / L ^ 3 := by positivity
  have hratio : Real.log (x ^ (1 / 4 : ℝ)) / Real.log (T1 x) = L ^ 3 / 4 := by
    rw [hY, hlogT]; field_simp
  -- z ≤ Y
  have hzY : T1 x ≤ x ^ (1 / 4 : ℝ) := by
    rw [← Real.log_le_log_iff (by rw [hT1]; exact Real.exp_pos _) (Real.rpow_pos_of_pos hx0 _), hY, hlogT]
    have h3 : (4:ℝ) ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    rw [div_le_div_iff₀ hL3 (by norm_num)]
    have := Real.exp_pos L
    nlinarith
  -- the exceptional set is covered
  set Y : ℝ := x ^ (1 / 4 : ℝ) with hYdef
  set N : ℕ := ⌊x⌋₊ + 1 with hN
  set D := (Finset.Icc 1 N).filter (fun d : ℕ => Y < d ∧ (Pplus d : ℝ) ≤ T1 x) with hD
  have hcover : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ Y < d ∧
          (Pplus d : ℝ) ≤ T1 x)) ⊆
      D.biUnion (fun d => ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n)) ∪
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => d ∣ n + 1))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, d, hd, hYd, hPd⟩ := hn
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
    have hdpos : 0 < d := by
      have : (0:ℝ) < d := lt_trans hYpos hYd
      exact_mod_cast this
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, hD]
    refine ⟨d, ⟨⟨hdpos, ?_⟩, hYd, hPd⟩, ?_⟩
    · rcases hd with h | h
      · have := Nat.le_of_dvd (by omega) h; omega
      · have := Nat.le_of_dvd (by omega) h; omega
    · rcases hd with h | h
      · exact Or.inl ⟨⟨hn1, hn2⟩, h⟩
      · exact Or.inr ⟨⟨hn1, hn2⟩, h⟩
  have hcard : ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ Y < d ∧
          (Pplus d : ℝ) ≤ T1 x)).card : ℕ) : ℝ) ≤ ∑ d ∈ D, 2 * (x + 1) * (1 / (d : ℝ)) := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card hcover)) ?_
    refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
    push_cast
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hdpos : 0 < d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1
    refine le_trans (Nat.cast_le.2 (Finset.card_union_le _ _)) ?_
    push_cast
    have h1 := card_dvd_le ⌊x⌋₊ d hdpos
    have h2 := card_dvd_succ_le ⌊x⌋₊ d hdpos
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hdr : (0:ℝ) < d := by exact_mod_cast hdpos
    calc _ ≤ (⌊x⌋₊ : ℝ) / d + ((⌊x⌋₊ : ℝ) + 1) / d := add_le_add h1 h2
      _ ≤ x / d + (x + 1) / d := by
          gcongr
      _ ≤ 2 * (x + 1) * (1 / (d : ℝ)) := by
          rw [← add_div]; rw [mul_one_div]
          gcongr; linarith
  -- Rankin
  have hrk := hz₀ (T1 x) Y N (by rw [hT1]; exact hzT) hzY
  rw [hratio] at hrk
  have hsum : ∑ d ∈ D, 2 * (x + 1) * (1 / (d : ℝ)) = 2 * (x + 1) * ∑ d ∈ D, (1 : ℝ) / d := by
    rw [← Finset.mul_sum]
  have hlogz : Real.log (T1 x) ≤ Real.exp L := by
    rw [hlogT]
    have : (1:ℝ) ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    rw [div_le_iff₀ hL3]
    have := Real.exp_pos L
    nlinarith
  -- final inequality
  have hD' : ∑ d ∈ D, (1 : ℝ) / d ≤ 200 * Real.exp (-(L ^ 3 / 4)) * Real.exp L := by
    refine le_trans hrk ?_
    have : 0 ≤ 200 * Real.exp (-(L ^ 3 / 4)) := by positivity
    exact mul_le_mul_of_nonneg_left hlogz this
  have hbig : 800 * Real.exp L ≤ Real.exp (L ^ 3 / 20) := by
    have h1 : 1 + (L ^ 3 / 20 - L) ≤ Real.exp (L ^ 3 / 20 - L) := by
      have := Real.add_one_le_exp (L ^ 3 / 20 - L); linarith
    have h2 : (800:ℝ) ≤ 1 + (L ^ 3 / 20 - L) := by
      have : L ^ 3 = L * L * L := by ring
      nlinarith [mul_nonneg hL0.le hL0.le]
    have h3 : Real.exp (L ^ 3 / 20) = Real.exp (L ^ 3 / 20 - L) * Real.exp L := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    have := Real.exp_pos L
    nlinarith
  have hexp : Real.exp (-(L ^ 3 / 4)) = Real.exp (-(L ^ 3) / 5) * Real.exp (-(L ^ 3 / 20)) := by
    rw [← Real.exp_add]; ring_nf
  calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ Y < d ∧
          (Pplus d : ℝ) ≤ T1 x)).card : ℝ) ≤ 2 * (x + 1) * ∑ d ∈ D, (1 : ℝ) / d := by
        rw [← hsum]; exact hcard
    _ ≤ 2 * (x + 1) * (200 * Real.exp (-(L ^ 3 / 4)) * Real.exp L) := by
        gcongr
    _ ≤ 2 * (2 * x) * (200 * Real.exp (-(L ^ 3 / 4)) * Real.exp L) := by
        gcongr; linarith
    _ = x * Real.exp (-(L ^ 3) / 5) * (Real.exp (-(L ^ 3 / 20)) * (800 * Real.exp L)) := by
        rw [hexp]; ring
    _ ≤ x * Real.exp (-(L ^ 3) / 5) * 1 := by
        gcongr
        have h4 : Real.exp (-(L ^ 3 / 20)) * Real.exp (L ^ 3 / 20) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-(L ^ 3 / 20)) * (800 * Real.exp L) ≤ Real.exp (-(L ^ 3 / 20)) * Real.exp (L ^ 3 / 20) :=
              by gcongr
          _ = 1 := h4
    _ = x * Real.exp (-(L ^ 3) / 5) := by ring
