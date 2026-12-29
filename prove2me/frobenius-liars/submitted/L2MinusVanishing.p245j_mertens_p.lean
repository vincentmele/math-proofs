import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_TaoFivePrimes_mawia_reciprocal_sum_bound

open L2MinusVanishing

namespace P245JMP

lemma mertens_two : ∃ Cm : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x)| ≤ Cm := by
  set K0 : ℝ := Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) with hK0
  refine ⟨|K0| + 4 / Real.log 2 ^ 3, fun x hx => ?_⟩
  have h := TaoFivePrimes.mawia_reciprocal_sum_bound x hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h4 : 4 / Real.log x ^ 3 ≤ 4 / Real.log 2 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hl2.le hlx 3)
  have e : (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) =
      ((∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) - K0) + K0 := by ring
  rw [e]
  calc _ ≤ |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) - K0| + |K0| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg (fun a _ => hf a)
  linarith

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

/-- A prime dividing `M` is at most `w`. -/
lemma dvd_M_le {w : ℝ} (hw : 5 ≤ w) {p : ℕ} (hp : p.Prime) (h : p ∣ Mw w) : p ≤ ⌊w⌋₊ := by
  have h5 : 5 ≤ ⌊w⌋₊ := Nat.le_floor (by norm_num; exact hw)
  unfold Mw at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h24 | hP
  · have : p ≤ 24 := Nat.le_of_dvd (by norm_num) h24
    have hp3 : p = 2 ∨ p = 3 := by
      interval_cases p <;> first | omega | (exfalso; revert h24 hp; decide)
    rcases hp3 with rfl | rfl <;> omega
  · unfold Pw at hP
    obtain ⟨ℓ, hℓ, hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hP
    have hℓp := (mem_Qw_iff.1 hℓ)
    have : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓp.1).1 hdvd
    subst this
    exact Nat.le_floor hℓp.2.2

/-- Every prime not in `𝒫_w` and not dividing `M` and not `q` is in `𝔅_w`. -/
lemma mem_Bw_of {w : ℝ} {p : ℕ} (hp : p.Prime) (hM : ¬ p ∣ Mw w) (hq : p ≠ qw w)
    (hP : p ∉ PwSet w) : p ∈ Bw w := by
  have h2 : p ≠ 2 := by
    rintro rfl; exact hM (by unfold Mw; exact Dvd.dvd.mul_right (by norm_num) _)
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hnot : ¬ (p % 4 = 1 ∨ ∃ ℓ ∈ Qw w, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) := fun h => hP ⟨hp, hM, hq, h⟩
  have hnot := not_or.1 hnot
  have hnot2 : ∀ ℓ ∈ Qw w, ¬ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) := fun ℓ hℓ h => hnot.2 ⟨ℓ, hℓ, h⟩
  refine ⟨hp, hM, by have := hnot.1; omega, fun ℓ hℓ hdvd => ?_⟩
  obtain ⟨hℓp, hℓ5, -⟩ := mem_Qw_iff.1 hℓ
  have hp2 := hp.two_le
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring_nf; omega
  rw [hfac] at hdvd
  have hn := not_or.1 (hnot2 ℓ hℓ)
  rcases (Nat.Prime.dvd_mul hℓp).1 hdvd with h | h
  · apply hn.1
    have : p % ℓ = 1 % ℓ := by
      have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).2 h
      exact this.symm
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  · apply hn.2
    have hlt := Nat.mod_lt p (show 0 < ℓ by omega)
    have h0 : (p + 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd h
    have h1 : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
    have hm : (p % ℓ + 1) % ℓ = 0 := by
      rw [Nat.add_mod p 1 ℓ, h1] at h0; exact h0
    by_cases hlt' : p % ℓ + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt'] at hm; omega
    · omega

end P245JMP

open P245JMP Classical in
theorem solution (η : ℝ → ℝ) (C' w₀' : ℝ)
    (h52 : ∀ w v : ℝ, w₀' ≤ w → Real.exp (Real.log w ^ 3) ≤ v →
      ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w), (1 : ℝ) / p ≤
        (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log v) + 3 * Real.log (Real.log w) + C') :
    ∃ C₁ w₁ : ℝ, ∀ w v : ℝ, w₁ ≤ w → Real.exp (Real.log w ^ 3) ≤ v →
      (1 - (1 / 2) * VR (Qw w) * (1 + η w)) * Real.log (Real.log v) - 4 * Real.log (Real.log w) - C₁ ≤
        ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ PwSet w), (1 : ℝ) / p := by
  obtain ⟨Cm, hCm⟩ := mertens_two
  refine ⟨2 * Cm + C' + 1, max 5 w₀', fun w v hw hv => ?_⟩
  have hw5 : 5 ≤ w := (le_max_left _ _).trans hw
  have hw0 : w₀' ≤ w := (le_max_right _ _).trans hw
  have hL : 1 ≤ Real.log w := by
    have := Real.log_le_log (by norm_num) hw5
    have h5 : (1:ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hv2 : 2 ≤ v := by
    have h1 : Real.exp 1 ≤ Real.exp (Real.log w ^ 3) := Real.exp_le_exp.2 (by nlinarith [one_le_pow₀ (n := 3) hL])
    have := Real.exp_one_gt_d9; linarith
  have h52' := h52 w v hw0 hv
  have hAll := (abs_le.1 (hCm v hv2)).1
  have hw2 := (abs_le.1 (hCm w (by linarith))).2
  -- decomposition of the primes up to v
  have hsub : Nat.primesLE ⌊v⌋₊ ⊆
      (((Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ PwSet w) ∪
        (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w)) ∪ Nat.primesLE ⌊w⌋₊) ∪ {qw w} := by
    intro p hp
    obtain ⟨hpv, hpp⟩ := Nat.mem_primesLE.1 hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    by_cases hP : p ∈ PwSet w
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hpp.one_lt.le, hpv⟩, hP⟩))
    · by_cases hq : p = qw w
      · exact Or.inr hq
      · by_cases hM : p ∣ Mw w
        · exact Or.inl (Or.inr (Nat.mem_primesLE.2 ⟨dvd_M_le hw5 hpp hM, hpp⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hpp.one_lt.le, hpv⟩, mem_Bw_of hpp hM hq hP⟩))
  have hnn : ∀ p : ℕ, 0 ≤ (1 : ℝ) / p := fun p => by positivity
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => (1 : ℝ) / p) (fun p _ _ => hnn p)
  have h2 := sum_union_le (((Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ PwSet w) ∪
        (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w)) ∪ Nat.primesLE ⌊w⌋₊) {qw w} (fun p : ℕ => (1 : ℝ) / p) hnn
  have h3 := sum_union_le ((Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ PwSet w) ∪
        (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w)) (Nat.primesLE ⌊w⌋₊) (fun p : ℕ => (1 : ℝ) / p) hnn
  have h4 := sum_union_le ((Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ PwSet w))
        ((Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w)) (fun p : ℕ => (1 : ℝ) / p) hnn
  have hq1 : ∑ p ∈ ({qw w} : Finset ℕ), (1 : ℝ) / p ≤ 1 := by
    rw [Finset.sum_singleton]
    rcases Nat.eq_zero_or_pos (qw w) with h | h
    · rw [h]; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
  have hL3 : Real.log (Real.log v) ≥ 0 := by
    apply Real.log_nonneg
    have : Real.log w ^ 3 ≤ Real.log v := by
      have := Real.log_le_log (Real.exp_pos _) hv; rwa [Real.log_exp] at this
    nlinarith [one_le_pow₀ (n := 3) hL]
  linarith
