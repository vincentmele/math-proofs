/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lc_reduction`, Prove2Me theorem 6df5dd31-2778-5bc9-975e-e6ab2b58eee3
  https://prove2.me/theorems/6df5dd31-2778-5bc9-975e-e6ab2b58eee3
Submission 23a2fa87-6bdb-4db5-98ea-b5293888f3bd by vincentmele,
  submitted 2026-12-30 19:43 UTC, accepted 2026-12-30 19:46 UTC.
Statement by vincentmele, published 2026-12-30 19:01 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lc_reduction`;
  26 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_p246a_lc_resid
import Theorems.Thm_LarsenShiftedCarmichael_p246a_lc_extend
import Theorems.Thm_LarsenShiftedCarmichael_p246a_lc_dirichlet
import Theorems.Thm_LarsenShiftedCarmichael_p246a_lc_final

namespace P261R
open LarsenShiftedCarmichael

private lemma lam_pos (M : ℕ) : 0 < lambdaA (-1) M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    omega

private lemma three_dvd_lcm {a b : ℕ} (h : 3 ∣ Nat.lcm a b) : 3 ∣ a ∨ 3 ∣ b :=
  (Nat.Prime.dvd_mul Nat.prime_three).1 (h.trans (Nat.lcm_dvd_mul a b))

private lemma four_dvd_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 4 ∣ Nat.lcm a b) : 4 ∣ a ∨ 4 ∣ b := by
  by_contra hn
  have hn := not_or.1 hn
  have h2 : 2 ^ 2 ∣ Nat.lcm a b := by simpa using h
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.lcm_ne_zero ha hb),
    Nat.factorization_lcm ha hb] at h2
  simp only [Finsupp.sup_apply] at h2
  have h3 : ¬ 2 ^ 2 ∣ a := by simpa using hn.1
  have h4 : ¬ 2 ^ 2 ∣ b := by simpa using hn.2
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha] at h3
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb] at h4
  omega

private lemma not_dvd_succ (p ℓ : ℕ) (hℓ5 : 5 ≤ ℓ) (h : p % ℓ = 1) : ¬ ℓ ∣ p + 1 := by
  intro hd
  have h1 : (p + 1) % ℓ = 0 := Nat.mod_eq_zero_of_dvd hd
  have h2 : (p + 1) % ℓ = 2 % ℓ := by
    have h1' : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, h, h1']
  rw [h2, Nat.mod_eq_of_lt (by omega)] at h1
  omega

private lemma prime_cases (ℓ : ℕ) (hℓ : ℓ.Prime) : ℓ = 2 ∨ ℓ = 3 ∨ 5 ≤ ℓ := by
  have := hℓ.two_le
  have h4 : ℓ ≠ 4 := by rintro rfl; norm_num at hℓ
  omega

private lemma gcd_dvd_six (m p : ℕ) (hm : m ≠ 0) (h4 : ¬ 4 ∣ p + 1) (h9 : ¬ 9 ∣ p + 1)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → ¬ ℓ ∣ p + 1) : Nat.gcd m (p + 1) ∣ 6 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hdvd
  have hm' : ℓ ^ k ∣ m := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hp' : ℓ ^ k ∣ p + 1 := hdvd.trans (Nat.gcd_dvd_right _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hℓm : ℓ ∣ m := (dvd_pow_self ℓ hk.ne').trans hm'
  have hℓp : ℓ ∣ p + 1 := (dvd_pow_self ℓ hk.ne').trans hp'
  rcases prime_cases ℓ hℓ with rfl | rfl | h5
  · have hk1 : k ≤ 1 := by
      by_contra hk2
      exact h4 ((pow_dvd_pow 2 (by omega : 2 ≤ k)).trans hp' |> fun h => by simpa using h)
    interval_cases k <;> decide
  · have hk1 : k ≤ 1 := by
      by_contra hk2
      exact h9 ((pow_dvd_pow 3 (by omega : 2 ≤ k)).trans hp' |> fun h => by simpa using h)
    interval_cases k <;> decide
  · exact absurd hℓp (hl ℓ hℓ h5 hℓm)

private lemma gcd_dvd_four (m p : ℕ) (hm : m ≠ 0) (h8 : ¬ 8 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → ¬ ℓ ∣ p + 1) : Nat.gcd m (p + 1) ∣ 4 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hdvd
  have hm' : ℓ ^ k ∣ m := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hp' : ℓ ^ k ∣ p + 1 := hdvd.trans (Nat.gcd_dvd_right _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hℓm : ℓ ∣ m := (dvd_pow_self ℓ hk.ne').trans hm'
  have hℓp : ℓ ∣ p + 1 := (dvd_pow_self ℓ hk.ne').trans hp'
  rcases prime_cases ℓ hℓ with rfl | rfl | h5
  · have hk1 : k ≤ 2 := by
      by_contra hk2
      exact h8 ((pow_dvd_pow 2 (by omega : 3 ≤ k)).trans hp' |> fun h => by simpa using h)
    interval_cases k <;> decide
  · exact absurd hℓp h3
  · exact absurd hℓp (hl ℓ hℓ h5 hℓm)

private lemma fin3 (g m μ lam : ℕ) (ρ r : ℤ) (hr : r = g * ρ)
    (K1 : 3 ∣ lam → ¬ 3 ∣ g) (K2 : ¬ 3 ∣ lam → ¬ 3 ∣ g → g % 3 = 1)
    (K5 : 3 ∣ lam → 3 ∣ m → r % 3 = 2) (K6 : 3 ∣ g → 3 ∣ μ → ρ % 3 = 1)
    (K7 : 3 ∣ μ → ρ % 3 ≠ 0) (K11 : 3 ∣ m → 3 ∣ g ∨ 3 ∣ μ) (hm3 : 3 ∣ μ → 3 ∣ m)
    (hn : ¬ ((3 ∣ lam → g % 3 = 2) ∧ (3 ∣ μ → ρ % 3 = 1))) :
    ¬ 3 ∣ g ∧ (2 * g) % 3 = 2 ∧ (3 ∣ μ → (2 * ρ) % 3 = 1) ∧ (3 ∣ m → r % 3 = 2) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (g : ℤ) % 3 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ρ % 3 = b := ⟨_, rfl⟩
  have hrab : r % 3 = (a * b) % 3 := by rw [hr, Int.mul_emod, ha, hb]
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> norm_num at hrab <;> omega

private lemma fin4 (g m μ lam : ℕ) (ρ r : ℤ) (hr : r = g * ρ) (hgodd : g % 2 = 1)
    (K3 : ¬ 4 ∣ lam → g % 4 = 1) (K4 : 4 ∣ lam → 4 ∣ m → r % 4 = 3)
    (K10 : 4 ∣ m → 4 ∣ μ) (K9 : 2 ∣ μ → ρ % 2 = 1) (hμm : 4 ∣ μ → 4 ∣ m)
    (hn : ¬ ((4 ∣ lam → g % 4 = 3) ∧ (4 ∣ μ → ρ % 4 = 1))) :
    (3 * g) % 4 = 3 ∧ (4 ∣ μ → (3 * ρ) % 4 = 1) ∧ (4 ∣ m → r % 4 = 3) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (g : ℤ) % 4 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ρ % 4 = b := ⟨_, rfl⟩
  have hrab : r % 4 = (a * b) % 4 := by rw [hr, Int.mul_emod, ha, hb]
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    norm_num at hrab <;> omega

end P261R

namespace P261R
open LarsenShiftedCarmichael

private lemma gcd_odd {m₀ : ℕ} {r₀ : ℤ} (hr₀ : IsLCCompatible r₀ m₀) : Odd (Int.gcd r₀ m₀) :=
  Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hr₀.2.1)

private lemma stage3 (m₀ : ℕ) (hm₀ : 0 < m₀) (r₀ : ℤ) (hr₀ : IsLCCompatible r₀ m₀) (p : ℕ) (hp : p.Prime)
    (hp36 : p % 36 = 5) (hpm : m₀ + 1 < p)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m₀ → p % ℓ = 1)
    (hg3 : ¬ 3 ∣ Int.gcd r₀ m₀) (hr3 : 3 ∣ m₀ → r₀ % 3 = 2) (hr2 : 2 ∣ m₀ → r₀ % 2 = 1) :
    ∃ r₁ : ℤ, r₁ ≡ r₀ [ZMOD m₀] ∧ r₁ ≡ 0 [ZMOD p] ∧ IsLCCompatible r₁ (p * m₀) ∧
      Int.gcd r₁ ((p * m₀ : ℕ) : ℤ) = p * Int.gcd r₀ m₀ ∧
      lambdaA (-1) (p * Int.gcd r₀ m₀) = Nat.lcm (lambdaA (-1) (Int.gcd r₀ m₀)) (p + 1) := by
  have hgm : Int.gcd r₀ m₀ ∣ m₀ := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r₀ m₀)
  have hgodd := gcd_odd hr₀
  have hnd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r₀ m₀ → ¬ ℓ ∣ p + 1 := by
    intro ℓ hℓ hℓg hℓp
    rcases prime_cases ℓ hℓ with rfl | rfl | h5
    · obtain ⟨j, hj⟩ := hgodd; omega
    · exact hg3 hℓg
    · exact not_dvd_succ p ℓ h5 (hl ℓ hℓ h5 (hℓg.trans hgm)) hℓp
  have hlnd : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m₀ → ¬ ℓ ∣ p + 1 :=
    fun ℓ hℓ h5 hℓm => not_dvd_succ p ℓ h5 (hl ℓ hℓ h5 hℓm)
  have h4 : ¬ 4 ∣ p + 1 := by omega
  have h9 : ¬ 9 ∣ p + 1 := by omega
  have hd6 := gcd_dvd_six m₀ p hm₀.ne' h4 h9 hlnd
  have hpr : ((Nat.gcd m₀ (p + 1) : ℕ) : ℤ) ∣ r₀ + 1 := by
    have hdm : Nat.gcd m₀ (p + 1) ∣ m₀ := Nat.gcd_dvd_left _ _
    generalize Nat.gcd m₀ (p + 1) = d at hd6 hdm ⊢
    have hd6' := Nat.le_of_dvd (by norm_num) hd6
    interval_cases d <;> push_cast <;> omega
  exact p246a_lc_extend m₀ hm₀ r₀ hr₀ p hp (by omega) hpm hnd hpr

private lemma stage4 (m₀ : ℕ) (hm₀ : 0 < m₀) (r₀ : ℤ) (hr₀ : IsLCCompatible r₀ m₀) (p : ℕ) (hp : p.Prime)
    (hp24 : p % 24 = 19) (hpm : m₀ + 1 < p)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m₀ → p % ℓ = 1)
    (hr4 : 4 ∣ m₀ → r₀ % 4 = 3) (hr2 : 2 ∣ m₀ → r₀ % 2 = 1) :
    ∃ r₁ : ℤ, r₁ ≡ r₀ [ZMOD m₀] ∧ r₁ ≡ 0 [ZMOD p] ∧ IsLCCompatible r₁ (p * m₀) ∧
      Int.gcd r₁ ((p * m₀ : ℕ) : ℤ) = p * Int.gcd r₀ m₀ ∧
      lambdaA (-1) (p * Int.gcd r₀ m₀) = Nat.lcm (lambdaA (-1) (Int.gcd r₀ m₀)) (p + 1) := by
  have hgm : Int.gcd r₀ m₀ ∣ m₀ := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r₀ m₀)
  have hgodd := gcd_odd hr₀
  have h3 : ¬ 3 ∣ p + 1 := by omega
  have hnd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r₀ m₀ → ¬ ℓ ∣ p + 1 := by
    intro ℓ hℓ hℓg hℓp
    rcases prime_cases ℓ hℓ with rfl | rfl | h5
    · obtain ⟨j, hj⟩ := hgodd; omega
    · exact h3 hℓp
    · exact not_dvd_succ p ℓ h5 (hl ℓ hℓ h5 (hℓg.trans hgm)) hℓp
  have hlnd : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m₀ → ¬ ℓ ∣ p + 1 :=
    fun ℓ hℓ h5 hℓm => not_dvd_succ p ℓ h5 (hl ℓ hℓ h5 hℓm)
  have h8 : ¬ 8 ∣ p + 1 := by omega
  have hd4 := gcd_dvd_four m₀ p hm₀.ne' h8 h3 hlnd
  have hpr : ((Nat.gcd m₀ (p + 1) : ℕ) : ℤ) ∣ r₀ + 1 := by
    have hdm : Nat.gcd m₀ (p + 1) ∣ m₀ := Nat.gcd_dvd_left _ _
    generalize Nat.gcd m₀ (p + 1) = d at hd4 hdm ⊢
    have hd4' := Nat.le_of_dvd (by norm_num) hd4
    interval_cases d <;> push_cast <;> omega
  exact p246a_lc_extend m₀ hm₀ r₀ hr₀ p hp (by omega) hpm hnd hpr

end P261R

namespace P261R
open LarsenShiftedCarmichael

private structure Res (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop where
  hμ : 0 < μ
  hrρ : r = (Int.gcd r m : ℤ) * ρ
  hmμ : m = Int.gcd r m * μ
  hodd : Odd (Int.gcd r m)
  K1 : 3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m
  K2 : ¬ 3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m → Int.gcd r m % 3 = 1
  K3 : ¬ 4 ∣ lambdaA (-1) (Int.gcd r m) → Int.gcd r m % 4 = 1
  K5 : 3 ∣ lambdaA (-1) (Int.gcd r m) → 3 ∣ m → r % 3 = 2
  K4 : 4 ∣ lambdaA (-1) (Int.gcd r m) → 4 ∣ m → r % 4 = 3
  K6 : 3 ∣ Int.gcd r m → 3 ∣ μ → ρ % 3 = 1
  K7 : 3 ∣ μ → ρ % 3 ≠ 0
  K9 : 2 ∣ μ → ρ % 2 = 1
  K10 : 4 ∣ m → 4 ∣ μ
  K11 : 3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ

private def Concl (m : ℕ) (r : ℤ) : Prop :=
  ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Nat.Coprime P₀ m ∧ r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧
    IsLCCompatible r' (P₀ * m) ∧ Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧
    ∃ t : ℤ, LCClass r' (P₀ * m) t ∧ t ≡ 1 [ZMOD 12]

private def Good3 (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop :=
  (3 ∣ lambdaA (-1) (Int.gcd r m) → Int.gcd r m % 3 = 2) ∧ (3 ∣ μ → ρ % 3 = 1)

private def Good4 (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop :=
  (4 ∣ lambdaA (-1) (Int.gcd r m) → Int.gcd r m % 4 = 3) ∧ (4 ∣ μ → ρ % 4 = 1)

private lemma Res.hm3 {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res m r ρ μ) : 3 ∣ μ → 3 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_left h _

private lemma Res.hm4 {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res m r ρ μ) : 4 ∣ μ → 4 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_left h _

private lemma Res.rodd {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res m r ρ μ) : 2 ∣ m → r % 2 = 1 := by
  intro h2
  have hμ2 : 2 ∣ μ := by
    have hc : Nat.Coprime 2 (Int.gcd r m) := Nat.coprime_two_left.2 R.hodd
    rw [R.hmμ] at h2
    exact hc.dvd_of_dvd_mul_left h2
  have h1 := R.K9 hμ2
  have hg : (Int.gcd r m : ℤ) % 2 = 1 := by obtain ⟨j, hj⟩ := R.hodd; omega
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (Int.gcd r m : ℤ) % 2 = a := ⟨_, rfl⟩
  rw [R.hrρ, Int.mul_emod, ha]
  rw [ha] at hg
  subst hg
  omega

private lemma coprime_big (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (h : m < p) : Nat.Coprime p m :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by have := Nat.le_of_dvd hm hd; omega)

private lemma branch_none (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (ρ : ℤ) (μ : ℕ)
    (R : Res m r ρ μ) (h3 : Good3 m r ρ μ) (h4 : Good4 m r ρ μ) : Concl m r := by
  refine ⟨1, r, one_pos, Nat.coprime_one_left _, Int.ModEq.refl _, Int.modEq_one, ?_, ?_, ?_⟩
  · rw [one_mul]; exact hr
  · simp
  · refine p246a_lc_final m hm r ρ μ R.hμ R.hrρ R.hmμ 1 one_pos r (Int.ModEq.refl _)
      (by rw [one_mul]; exact hr) (by simp) 1 1 (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num)
      False False ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; exact Or.inl (by simpa using h)
    · intro h; exact Or.inl (by simpa using h)
    · intro h
      rcases h with h | h
      · simpa using h3.1 h
      · exact h.elim
    · intro h; simpa using h3.2 h
    · intro h
      rcases h with h | h
      · simpa using h4.1 h
      · exact h.elim
    · intro h; simpa using h4.2 h

private lemma branch3 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (ρ : ℤ) (μ : ℕ)
    (R : Res m r ρ μ) (n3 : ¬ Good3 m r ρ μ) (h4 : Good4 m r ρ μ) (p₃ : ℕ) (hp3 : p₃.Prime)
    (hp3K : p₃ % 36 = 5) (hp3m : m + 1 < p₃)
    (hp3l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → p₃ % ℓ = 1) : Concl m r := by
  have f3 := fin3 (Int.gcd r m) m μ (lambdaA (-1) (Int.gcd r m)) ρ r R.hrρ R.K1 R.K2 R.K5 R.K6
    R.K7 R.K11 R.hm3 n3
  obtain ⟨r₁, hr₁m, hr₁p, hc, hg, hlam⟩ := stage3 m hm r hr p₃ hp3 hp3K hp3m hp3l f3.1 f3.2.2.2 R.rodd
  have hcop : Nat.Coprime p₃ m := coprime_big p₃ m hp3 hm (by omega)
  refine ⟨p₃, r₁, hp3.pos, hcop, hr₁m, hr₁p, hc, ?_, ?_⟩
  · rw [← Nat.cast_mul]; exact hg
  · refine p246a_lc_final m hm r ρ μ R.hμ R.hrρ R.hmμ p₃ hp3.pos r₁ hr₁m hc hg 2 1 (Or.inr rfl)
      (Or.inl rfl) (by omega) (by omega) True False ?_ ?_ ?_ ?_ ?_ ?_
    · intro _; exact Or.inr trivial
    · intro h
      rw [hlam] at h
      rcases four_dvd_lcm (lam_pos _).ne' (Nat.succ_ne_zero p₃) h with h | h
      · exact Or.inl h
      · omega
    · intro _; exact f3.2.1
    · intro h; have := f3.2.2.1 h; simpa using this
    · intro h
      rcases h with h | h
      · simpa using h4.1 h
      · exact h.elim
    · intro h; simpa using h4.2 h

private lemma branch4 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (ρ : ℤ) (μ : ℕ)
    (R : Res m r ρ μ) (h3 : Good3 m r ρ μ) (n4 : ¬ Good4 m r ρ μ) (p₄ : ℕ) (hp4 : p₄.Prime)
    (hp4K : p₄ % 24 = 19) (hp4m : m + 1 < p₄)
    (hp4l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → p₄ % ℓ = 1) : Concl m r := by
  have hgodd : (Int.gcd r m) % 2 = 1 := Nat.odd_iff.1 R.hodd
  have f4 := fin4 (Int.gcd r m) m μ (lambdaA (-1) (Int.gcd r m)) ρ r R.hrρ hgodd R.K3 R.K4 R.K10
    R.K9 R.hm4 n4
  obtain ⟨r₁, hr₁m, hr₁p, hc, hg, hlam⟩ := stage4 m hm r hr p₄ hp4 hp4K hp4m hp4l f4.2.2 R.rodd
  have hcop : Nat.Coprime p₄ m := coprime_big p₄ m hp4 hm (by omega)
  refine ⟨p₄, r₁, hp4.pos, hcop, hr₁m, hr₁p, hc, ?_, ?_⟩
  · rw [← Nat.cast_mul]; exact hg
  · refine p246a_lc_final m hm r ρ μ R.hμ R.hrρ R.hmμ p₄ hp4.pos r₁ hr₁m hc hg 1 3 (Or.inl rfl)
      (Or.inr rfl) (by omega) (by omega) False True ?_ ?_ ?_ ?_ ?_ ?_
    · intro h
      rw [hlam] at h
      rcases three_dvd_lcm h with h | h
      · exact Or.inl h
      · omega
    · intro _; exact Or.inr trivial
    · intro h
      rcases h with h | h
      · simpa using h3.1 h
      · exact h.elim
    · intro h; simpa using h3.2 h
    · intro _; exact f4.1
    · intro h; have := f4.2.1 h; simpa using this

private lemma branch34 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (ρ : ℤ) (μ : ℕ)
    (R : Res m r ρ μ) (n3 : ¬ Good3 m r ρ μ) (n4 : ¬ Good4 m r ρ μ) (p₃ : ℕ) (hp3 : p₃.Prime)
    (hp3K : p₃ % 36 = 5) (hp3m : m + 1 < p₃)
    (hp3l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → p₃ % ℓ = 1) (p₄ : ℕ) (hp4 : p₄.Prime)
    (hp4K : p₄ % 24 = 19) (hp4m : p₃ * m + 1 < p₄)
    (hp4l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ p₃ * m → p₄ % ℓ = 1) : Concl m r := by
  have hgodd : (Int.gcd r m) % 2 = 1 := Nat.odd_iff.1 R.hodd
  have f3 := fin3 (Int.gcd r m) m μ (lambdaA (-1) (Int.gcd r m)) ρ r R.hrρ R.K1 R.K2 R.K5 R.K6
    R.K7 R.K11 R.hm3 n3
  have f4 := fin4 (Int.gcd r m) m μ (lambdaA (-1) (Int.gcd r m)) ρ r R.hrρ hgodd R.K3 R.K4 R.K10
    R.K9 R.hm4 n4
  obtain ⟨r₃, hr₃m, hr₃p, hc₃, hg₃, hlam₃⟩ :=
    stage3 m hm r hr p₃ hp3 hp3K hp3m hp3l f3.1 f3.2.2.2 R.rodd
  have hp3odd : p₃ % 2 = 1 := by omega
  have hm3m : 0 < p₃ * m := Nat.mul_pos hp3.pos hm
  have hr₃4 : 4 ∣ m → r₃ % 4 = r % 4 := fun h => by
    have h1 := Int.ModEq.of_dvd (by exact_mod_cast h : ((4 : ℕ) : ℤ) ∣ (m : ℤ)) hr₃m
    unfold Int.ModEq at h1; simpa using h1
  have hr₃2 : 2 ∣ m → r₃ % 2 = r % 2 := fun h => by
    have h1 := Int.ModEq.of_dvd (by exact_mod_cast h : ((2 : ℕ) : ℤ) ∣ (m : ℤ)) hr₃m
    unfold Int.ModEq at h1; simpa using h1
  have hc2 : Nat.Coprime 2 p₃ := Nat.coprime_two_left.2 (Nat.odd_iff.2 hp3odd)
  have hmle : m ≤ p₃ * m := Nat.le_mul_of_pos_left m hp3.pos
  have hp3le : p₃ ≤ p₃ * m := Nat.le_mul_of_pos_right p₃ hm
  obtain ⟨r₄, hr₄m, hr₄p, hc₄, hg₄, hlam₄⟩ := stage4 (p₃ * m) hm3m r₃ hc₃ p₄ hp4 hp4K hp4m hp4l
    (by
      intro h4
      have h4m : 4 ∣ m := by
        have hc : Nat.Coprime 4 p₃ := by simpa using Nat.Coprime.pow_left 2 hc2
        exact hc.dvd_of_dvd_mul_left h4
      rw [hr₃4 h4m]; exact f4.2.2 h4m)
    (by
      intro h2
      have h2m : 2 ∣ m := hc2.dvd_of_dvd_mul_left h2
      rw [hr₃2 h2m]; exact R.rodd h2m)
  have hcop3 : Nat.Coprime p₃ m := coprime_big p₃ m hp3 hm (by omega)
  have hcop4 : Nat.Coprime p₄ m := coprime_big p₄ m hp4 hm (by omega)
  have hcop43 : Nat.Coprime p₄ p₃ := coprime_big p₄ p₃ hp4 hp3.pos (by omega)
  have e : p₄ * p₃ * m = p₄ * (p₃ * m) := Nat.mul_assoc _ _ _
  have hr₄m' : r₄ ≡ r [ZMOD m] :=
    (Int.ModEq.of_dvd (by exact_mod_cast Dvd.intro_left p₃ rfl) hr₄m).trans hr₃m
  have hr₄p3 : r₄ ≡ 0 [ZMOD p₃] :=
    (Int.ModEq.of_dvd (by exact_mod_cast Dvd.intro m rfl) hr₄m).trans hr₃p
  have hr₄pp : r₄ ≡ 0 [ZMOD ((p₄ * p₃ : ℕ) : ℤ)] := by
    have h1 : (p₄ : ℤ) ∣ r₄ := Int.modEq_zero_iff_dvd.1 hr₄p
    have h2 : (p₃ : ℤ) ∣ r₄ := Int.modEq_zero_iff_dvd.1 hr₄p3
    have hcc : IsCoprime (p₄ : ℤ) (p₃ : ℤ) := Nat.isCoprime_iff_coprime.2 hcop43
    refine Int.modEq_zero_iff_dvd.2 ?_
    push_cast
    exact hcc.mul_dvd h1 h2
  have hgcd'' : Int.gcd r₄ ((p₄ * p₃ * m : ℕ) : ℤ) = p₄ * p₃ * Int.gcd r m := by
    rw [e, hg₄, hg₃]; ring
  have hcomp : IsLCCompatible r₄ (p₄ * p₃ * m) := by rw [e]; exact hc₄
  have a1 : p₄ % 3 = 1 := by omega
  have a2 : p₃ % 3 = 2 := by omega
  have a3 : p₄ % 4 = 3 := by omega
  have a4 : p₃ % 4 = 1 := by omega
  have hP3 : p₄ * p₃ % 3 = 2 := by rw [Nat.mul_mod, a1, a2]
  have hP4 : p₄ * p₃ % 4 = 3 := by rw [Nat.mul_mod, a3, a4]
  obtain ⟨t, ht⟩ := p246a_lc_final m hm r ρ μ R.hμ R.hrρ R.hmμ (p₄ * p₃) (Nat.mul_pos hp4.pos hp3.pos)
    r₄ hr₄m' hcomp hgcd'' 2 3 (Or.inr rfl) (Or.inr rfl) hP3 hP4 True True
    (fun _ => Or.inr trivial) (fun _ => Or.inr trivial) (fun _ => f3.2.1)
    (fun h => by have := f3.2.2.1 h; simpa using this) (fun _ => f4.1)
    (fun h => by have := f4.2.1 h; simpa using this)
  refine ⟨p₄ * p₃, r₄, Nat.mul_pos hp4.pos hp3.pos, Nat.Coprime.mul_left hcop4 hcop3, hr₄m', hr₄pp,
    hcomp, ?_, t, ht⟩
  rw [← Nat.cast_mul]; exact hgcd''

private lemma kp36 (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 36) : ℓ ≤ 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

private lemma kp24 (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 24) : ℓ ≤ 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

end P261R

open LarsenShiftedCarmichael P261R in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lc_reduction (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Nat.Coprime P₀ m ∧ r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧
      IsLCCompatible r' (P₀ * m) ∧ Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧
      ∃ t : ℤ, LCClass r' (P₀ * m) t ∧ t ≡ 1 [ZMOD 12] := by
  obtain ⟨ρ, μ, hμpos, hrρ, hmμ, hρμ, hgodd, K1, K2, K3, K5, K4, K6, K7, K9, K10, K11⟩ :=
    p246a_lc_resid m hm r hr
  have R : Res m r ρ μ := ⟨hμpos, hrρ, hmμ, hgodd, K1, K2, K3, K5, K4, K6, K7, K9, K10, K11⟩
  obtain ⟨p₃, hp3, hp3N, hp3K, hp3l⟩ :=
    p246a_lc_dirichlet 36 5 m (by norm_num) kp36 (by norm_num) hm.ne' (m + 1)
  obtain ⟨p₄, hp4, hp4N, hp4K, hp4l⟩ :=
    p246a_lc_dirichlet 24 19 (p₃ * m) (by norm_num) kp24 (by norm_num)
      (Nat.mul_pos hp3.pos hm).ne' (p₃ * m + 1)
  have hp3K' : p₃ % 36 = 5 := by omega
  have hp4K' : p₄ % 24 = 19 := by omega
  have hmle : m ≤ p₃ * m := Nat.le_mul_of_pos_left m hp3.pos
  have hp4l' : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → p₄ % ℓ = 1 :=
    fun ℓ hℓ h5 hd => hp4l ℓ hℓ h5 (dvd_mul_of_dvd_right hd p₃)
  by_cases h3 : Good3 m r ρ μ <;> by_cases h4 : Good4 m r ρ μ
  · exact branch_none m hm r hr ρ μ R h3 h4
  · exact branch4 m hm r hr ρ μ R h3 h4 p₄ hp4 hp4K' (by omega) hp4l'
  · exact branch3 m hm r hr ρ μ R h3 h4 p₃ hp3 hp3K' hp3N hp3l
  · exact branch34 m hm r hr ρ μ R h3 h4 p₃ hp3 hp3K' hp3N hp3l p₄ hp4 hp4K' hp4N hp4l
