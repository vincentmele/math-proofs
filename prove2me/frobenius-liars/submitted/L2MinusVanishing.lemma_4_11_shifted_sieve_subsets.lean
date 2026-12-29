import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_2_fundamental_lemma
import Theorems.Thm_L2MinusVanishing_p245e_li_facts
import Theorems.Thm_L2MinusVanishing_p245e_shifted_omega2
import Theorems.Thm_L2MinusVanishing_p245e_shifted_r0
import Theorems.Thm_L2MinusVanishing_p245e_shifted_r1

open L2MinusVanishing

namespace P245M411

/-- `ω` restricted to the primes of `R`. -/
noncomputable def omR (R : Finset ℕ) (ℓ : ℕ) : ℝ := if ℓ ∈ R then omegaShifted ℓ else 0

lemma omegaShifted_nonneg (ℓ : ℕ) : 0 ≤ omegaShifted ℓ := by
  unfold omegaShifted
  split_ifs with h
  · have : (5 : ℝ) ≤ ℓ := by exact_mod_cast h
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    positivity
  · exact le_rfl

lemma omR_nonneg (R : Finset ℕ) (ℓ : ℕ) : 0 ≤ omR R ℓ := by
  unfold omR; split_ifs
  · exact omegaShifted_nonneg ℓ
  · exact le_rfl

lemma omR_le (R : Finset ℕ) (ℓ : ℕ) : omR R ℓ ≤ omegaShifted ℓ := by
  unfold omR; split_ifs
  · exact le_rfl
  · exact omegaShifted_nonneg ℓ

lemma vanishes (R : Finset ℕ) : VanishesOff (R : Set ℕ) (omR R) := by
  intro p _ hp
  have : p ∉ R := hp
  unfold omR; rw [if_neg this]

lemma omega1 (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) : Omega1 (omR R) 2 := by
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hpR : p ∈ R
  · have h5 : 5 ≤ p := (hR p hpR).2
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
    unfold omR omegaShifted
    rw [if_pos hpR, if_pos h5]
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have e : 2 * (p : ℝ) / ((p : ℝ) - 1) / p = 2 / ((p : ℝ) - 1) := by field_simp
    rw [e]
    constructor
    · positivity
    · rw [div_le_iff₀ h1]; linarith
  · unfold omR; rw [if_neg hpR]; simp; linarith

lemma sifted_eq (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) (t z : ℝ) (hz : ∀ ℓ ∈ R, (ℓ : ℝ) < z) :
    siftedCount (shiftedSeq t) (R : Set ℕ) z = SR t R := by
  classical
  unfold siftedCount shiftedSeq SR
  rw [Multiset.filter_map, Multiset.card_map]
  have : ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1) =
      (((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3)).filter
        (fun p : ℕ => ∀ ℓ : ℕ, ℓ.Prime → ℓ ∈ (R : Set ℕ) → (ℓ : ℝ) < z → ¬ (ℓ : ℤ) ∣ (p : ℤ) ^ 2 - 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_coe]
    constructor
    · rintro ⟨hp, hp1, hp2, h⟩
      refine ⟨⟨hp, hp1, hp2⟩, fun ℓ hℓ hℓR hlz hd => h ℓ hℓR ?_⟩
      have hp1' : 1 ≤ p ^ 2 := by have := hp1.one_lt; nlinarith
      have : ((ℓ : ℤ)) ∣ (((p ^ 2 - 1 : ℕ)) : ℤ) := by
        rw [Nat.cast_sub hp1']; push_cast; exact hd
      exact_mod_cast this
    · rintro ⟨⟨hp, hp1, hp2⟩, h⟩
      refine ⟨hp, hp1, hp2, fun ℓ hℓR hd => h ℓ (hR ℓ hℓR).1 hℓR (hz ℓ hℓR) ?_⟩
      have hp1' : 1 ≤ p ^ 2 := by have := hp1.one_lt; nlinarith
      have : ((ℓ : ℤ)) ∣ (((p ^ 2 - 1 : ℕ)) : ℤ) := by exact_mod_cast hd
      rw [Nat.cast_sub hp1'] at this; push_cast at this; exact this
  rw [this]
  rfl

lemma W_eq (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) (z : ℝ) (hz : ∀ ℓ ∈ R, (ℓ : ℝ) < z) :
    sieveW (omR R) z = VR R := by
  classical
  unfold sieveW VR
  symm
  rw [← Finset.prod_subset (s₁ := R)
    (s₂ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z))]
  · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have h5 := (hR ℓ hℓ).2
    have hl : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
    unfold omR omegaShifted
    rw [if_pos hℓ, if_pos h5]
    have : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have : (ℓ : ℝ) ≠ 0 := by linarith
    field_simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.2 (hz p hp), (hR p hp).1, hz p hp⟩
  · intro p hp hnot
    have : p ∉ R := fun h => hnot h
    unfold omR; rw [if_neg this]; simp

lemma VR_nonneg (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) : 0 ≤ VR R := by
  unfold VR
  apply Finset.prod_nonneg
  intro ℓ hℓ
  have hl : (5 : ℝ) ≤ ℓ := by exact_mod_cast (hR ℓ hℓ).2
  have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one h1]; linarith
  linarith

lemma omega2_R (R : Finset ℕ) (A₂ : ℝ) (h : Omega2 omegaShifted 2 A₂) : Omega2 (omR R) 2 A₂ := by
  intro w z hw hwz
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (h w z hw hwz)
  have hp' := (Finset.mem_filter.1 hp).2
  have hp0 : (0 : ℝ) < p := by
    have := hp'.1.pos; exact_mod_cast this
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.1.one_le)
  have := omR_le R p
  have h2 : omR R p * Real.log p ≤ omegaShifted p * Real.log p :=
    mul_le_mul_of_nonneg_right this hlog
  exact div_le_div_of_nonneg_right h2 hp0.le

lemma sieveRem_eq (R : Finset ℕ) (A : Multiset ℤ) (X : ℝ) (d : ℕ) (hd : SupportedOn (R : Set ℕ) d) :
    sieveRem A (omR R) X d = sieveRem A omegaShifted X d := by
  unfold sieveRem omegaSq
  congr 3
  refine Finset.prod_congr rfl fun p hp => ?_
  have : p ∈ R := hd p hp
  unfold omR; rw [if_pos this]

lemma supp_mono (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) (d : ℕ) (hd : SupportedOn (R : Set ℕ) d) :
    SupportedOn {p : ℕ | 5 ≤ p} d := fun p hp => (hR p (hd p hp)).2

lemma r0_R (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) (A : Multiset ℤ) (X L A₀' : ℝ)
    (h : CondR0 A {p : ℕ | 5 ≤ p} omegaShifted X L A₀') : CondR0 A (R : Set ℕ) (omR R) X L A₀' := by
  intro d hsq hd
  rw [sieveRem_eq R A X d hd]
  exact h d hsq (supp_mono R hR d hd)

open Classical in
lemma r1_R (R : Finset ℕ) (hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ) (A : Multiset ℤ) (X κ α U C₀ K : ℝ)
    (h : CondR1 A {p : ℕ | 5 ≤ p} omegaShifted X κ α U C₀ K) : CondR1 A (R : Set ℕ) (omR R) X κ α U C₀ K := by
  unfold CondR1 at h ⊢
  refine le_trans ?_ h
  calc _ = ∑ d ∈ (Finset.range ⌈X ^ α * Real.log X ^ (-C₀)⌉₊).filter
          (fun d : ℕ => (d : ℝ) < X ^ α * Real.log X ^ (-C₀) ∧ Squarefree d ∧ SupportedOn (R : Set ℕ) d),
          |sieveRem A omegaShifted X d| := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [sieveRem_eq R A X d (Finset.mem_filter.1 hd).2.2.2]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, hd.2.1, hd.2.2.1, supp_mono R hR d hd.2.2.2⟩
        · intro d _ _; exact abs_nonneg _

end P245M411

open P245M411 in
theorem solution :
    ∃ t₁ C : ℝ, ∀ t : ℝ, t₁ ≤ t → ∀ z : ℝ, 5 < z → z ≤ li t / 2 →
      ∀ R : Finset ℕ, (∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < z) →
        |(SR t R : ℝ) - li t / 2 * VR R| ≤
          C * (li t / 2 * VR R) *
            (Real.exp (-(Real.log (li t / 2) / Real.log z) / 2 *
                (Real.log (Real.log (li t / 2) / Real.log z) -
                  Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log z))) - Real.log 4 - 2)) +
              1 / Real.log t) := by
  obtain ⟨t₂a, ht₂a, hf⟩ := L2MinusVanishing.p245e_li_facts
  obtain ⟨A₂, hA₂, hΩ2⟩ := L2MinusVanishing.p245e_shifted_omega2
  obtain ⟨t₂b, ht₂b, hr0⟩ := L2MinusVanishing.p245e_shifted_r0
  obtain ⟨t₂c, ht₂c, hr1⟩ := L2MinusVanishing.p245e_shifted_r1
  have key : ∀ U' : ℝ, ∃ C₀ K : ℝ, 1 ≤ U' → 0 < C₀ ∧ ∀ t : ℝ, t₂c ≤ t →
      CondR1 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 2 (1 / 2) U' C₀ K := by
    intro U'
    by_cases h : 1 ≤ U'
    · obtain ⟨C₀, K, h1, h2⟩ := hr1 U' h
      exact ⟨C₀, K, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, 0, fun h' => absurd h' h⟩
  choose C₀ K hCK using key
  obtain ⟨C, hC⟩ := L2MinusVanishing.lemma_4_2_fundamental_lemma 2 (1 / 2) 2 A₂ (5 / 2) 1 C₀ K
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA₂ (by norm_num) le_rfl
  refine ⟨max (max t₂a t₂b) t₂c, 6 * max C 0, ?_⟩
  intro t ht z hz5 hzX R hRz
  have hR : ∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ := fun ℓ hℓ => ⟨(hRz ℓ hℓ).1, (hRz ℓ hℓ).2.1⟩
  have hRz' : ∀ ℓ ∈ R, (ℓ : ℝ) < z := fun ℓ hℓ => (hRz ℓ hℓ).2.2
  have ht2a : t₂a ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2b : t₂b ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht2c : t₂c ≤ t := le_trans (le_max_right _ _) ht
  have ht2 : 2 ≤ t := le_trans ht₂a ht2a
  obtain ⟨hX1, hXt, hhalf, h8, h4⟩ := hf t ht2a
  set X := li t / 2 with hX
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hX1' : 1 < X := by
    by_contra h
    push_neg at h
    have : X ≤ 1 := h
    have hXpos : 0 < X := by
      by_contra h'
      push_neg at h'
      have : X * Real.log t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' hlt.le
      linarith
    have : Real.log X ≤ 0 := Real.log_nonpos hXpos.le h
    linarith
  have hz2 : 2 ≤ z := by linarith
  have hconc := hC (shiftedSeq t) (R : Set ℕ) (omR R) X 3 hX1' (by norm_num) (vanishes R)
    (omega1 R hR) (omega2_R R A₂ hΩ2) (r0_R R hR _ _ _ _ (hr0 t ht2b))
    (fun U' hU' => ⟨(hCK U' hU').1, r1_R R hR _ _ _ _ _ _ _ ((hCK U' hU').2 t ht2c)⟩) z hz2 hzX
  rw [sifted_eq R hR t z hRz', W_eq R hR z hRz'] at hconc
  set E := Real.exp (-(1 / 2) * (Real.log X / Real.log z) *
      (Real.log (Real.log X / Real.log z) - Real.log (Real.log (3 * (Real.log X / Real.log z))) -
        Real.log (2 / (1 / 2)) - 2)) with hE
  have hE' : E = Real.exp (-(Real.log X / Real.log z) / 2 *
      (Real.log (Real.log X / Real.log z) - Real.log (Real.log (3 * (Real.log X / Real.log z))) -
        Real.log 4 - 2)) := by
    rw [hE, show (2 : ℝ) / (1 / 2) = 4 by norm_num]
    congr 1
    ring
  have hLX : 0 < Real.log X := by linarith
  have hnegU : Real.log X ^ (-(1 : ℝ)) ≤ 2 * (1 / Real.log t) := by
    rw [Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hLX]
    have : 2 * (1 / Real.log t) * Real.log X = 2 * Real.log X / Real.log t := by ring
    rw [this, le_div_iff₀ hlt]
    linarith
  have hVpos := VR_nonneg R hR
  have hP : 0 ≤ X * VR R := mul_nonneg (by linarith) hVpos
  set P := X * VR R with hPdef
  set r := 1 / Real.log t with hr
  have hr0 : 0 ≤ r := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hcC : C ≤ max C 0 := le_max_left _ _
  have hq : 0 ≤ Real.log X ^ (-(1 : ℝ)) := by positivity
  have hfinal : |(SR t R : ℝ) - P| ≤ C * P * (E + 3 * Real.log X ^ (-(1 : ℝ))) := hconc
  rw [hE'] at hfinal
  rw [hE'] at hE0
  set E' := Real.exp (-(Real.log X / Real.log z) / 2 *
      (Real.log (Real.log X / Real.log z) - Real.log (Real.log (3 * (Real.log X / Real.log z))) -
        Real.log 4 - 2)) with hE'def
  calc |(SR t R : ℝ) - P| ≤ C * P * (E' + 3 * Real.log X ^ (-(1 : ℝ))) := hfinal
    _ ≤ max C 0 * P * (E' + 3 * Real.log X ^ (-(1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcC hP
    _ ≤ max C 0 * P * (E' + 6 * r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := hnegU
        linarith
    _ ≤ 6 * max C 0 * P * (E' + r) := by
        have h1 : 0 ≤ max C 0 * P := mul_nonneg hc0 hP
        have : E' + 6 * r ≤ 6 * (E' + r) := by linarith
        calc max C 0 * P * (E' + 6 * r) ≤ max C 0 * P * (6 * (E' + r)) :=
              mul_le_mul_of_nonneg_left this h1
          _ = 6 * max C 0 * P * (E' + r) := by ring
