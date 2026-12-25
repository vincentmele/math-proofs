-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_WilliamsVariants_rigid_order_two_count

namespace P211r

lemma prod_mod_24 (s : Finset ℕ) (h : ∀ p ∈ s, p % 24 = 11) :
    (∏ p ∈ s, p) % 24 = if Even s.card then 1 else 11 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_mod,
      h a (Finset.mem_insert_self a s),
      ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]
    by_cases he : Even s.card
    · simp [he, Nat.even_add_one]
    · simp [he, Nat.even_add_one]

lemma sq_sub_one_eq (p : ℕ) (hp : 1 ≤ p) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have h : (k + 1) ^ 2 = k * (k + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

lemma super_of_rigid {w : ℕ} (h : WilliamsVariants.IsRigidOrderTwo w) :
    WilliamsVariants.IsSuperCarmichael w := by
  obtain ⟨hsq, h1, hnp, hp⟩ := h
  refine ⟨hsq, h1, hnp, fun p hpw => ?_⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpw
  have h2 := hp p hpw
  rw [sq_sub_one_eq p hpp.one_le] at h2
  exact ⟨(dvd_mul_right (p - 1) (p + 1)).trans h2, (dvd_mul_left (p + 1) (p - 1)).trans h2⟩

lemma infinite_of_count (S : Set ℕ) (c : ℝ) (hc : 0 < c) (T₀ : ℝ)
    (h : ∀ T : ℝ, T₀ ≤ T → ∃ A : Finset ℕ, (∀ n ∈ A, n ∈ S) ∧ T ^ c ≤ (A.card : ℝ)) :
    S.Infinite := by
  intro hfin
  set m := hfin.toFinset.card with hm
  set T : ℝ := max (max T₀ 1) (((m : ℝ) + 1) ^ (1 / c)) with hT
  have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTT0 : T₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTm : ((m : ℝ) + 1) ^ (1 / c) ≤ T := le_max_right _ _
  obtain ⟨A, hAS, hAc⟩ := h T hTT0
  have hAm : A.card ≤ m := by
    apply Finset.card_le_card
    intro n hn
    exact hfin.mem_toFinset.2 (hAS n hn)
  have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / c) := by positivity
  have hlow : ((m : ℝ) + 1) ≤ T ^ c := by
    calc ((m : ℝ) + 1) = (((m : ℝ) + 1) ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one]
      _ ≤ T ^ c := Real.rpow_le_rpow hpos hTm hc.le
  have : ((m : ℝ) + 1) ≤ (m : ℝ) := by
    calc ((m : ℝ) + 1) ≤ T ^ c := hlow
      _ ≤ (A.card : ℝ) := hAc
      _ ≤ (m : ℝ) := by exact_mod_cast hAm
  linarith

end P211r

open Classical in
theorem solution :
    (∀ w : ℕ, WilliamsVariants.IsRigidOrderTwo w → (∀ p ∈ w.primeFactors, p % 24 = 11) →
      w % 24 = 1 ∧ Even w.primeFactors.card) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter WilliamsVariants.IsSuperCarmichael).card : ℝ)) ∧
    ({w : ℕ | WilliamsVariants.IsRigidOrderTwo w}.Infinite ∧
      {N : ℕ | WilliamsVariants.IsSuperCarmichael N}.Infinite) := by
  obtain ⟨c, hc, T₀, hT⟩ := WilliamsVariants.rigid_order_two_count
  refine ⟨?_, ⟨c, hc, T₀, fun T hT' => (hT T hT').trans ?_⟩, ?_, ?_⟩
  · intro w hw hmod
    obtain ⟨hsq, h1, hnp, hp⟩ := hw
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hmod' := P211r.prod_mod_24 w.primeFactors hmod
    rw [hprod] at hmod'
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
    have hpw : p ∈ w.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpd, by omega⟩
    have h24 : 24 ∣ p ^ 2 - 1 := by
      have hp11 := hmod p hpw
      have : p ^ 2 % 24 = 1 := by
        rw [Nat.pow_mod, hp11] <;> norm_num
      omega
    have h24w : 24 ∣ w - 1 := h24.trans (hp p hpw)
    have hw24 : w % 24 = 1 := by omega
    refine ⟨hw24, ?_⟩
    by_contra hne
    rw [if_neg hne] at hmod'
    omega
  · refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1, P211r.super_of_rigid hn.2.1⟩
  · refine P211r.infinite_of_count _ c hc T₀ fun T hT' => ⟨_, ?_, hT T hT'⟩
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact hn.2.1
  · refine P211r.infinite_of_count _ c hc T₀ fun T hT' => ⟨_, ?_, hT T hT'⟩
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact P211r.super_of_rigid hn.2.1
