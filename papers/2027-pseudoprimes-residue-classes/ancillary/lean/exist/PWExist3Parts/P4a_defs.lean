import Mathlib
import PWExistStatement
import PWExist2b78
import PWExist2bProp74
import PWExist2a
import PWBases
import P1_chi
import P2a_adm
import P2b_flip
import P2c_l77
import P3_core

namespace PW2a

/-! ### The covered bases for the even classes (the review of the notes on existence, item 4), and Theorem 1.8 -/

/-- the review of the notes on existence, item 4: `R1Good a := ∃ b e, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ (b % 12 ∉ {0,3,8,11} ∨ (Even e ∧ b % 12 ∉ {0,1,4,9}))`
(the sets written as conjunctions of `≠`). -/
def R1Good (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧
    ((b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11) ∨
      (Even e ∧ b % 12 ≠ 0 ∧ b % 12 ≠ 1 ∧ b % 12 ≠ 4 ∧ b % 12 ≠ 9))

/-- the review of the notes on existence, item 4: `EvenCovered a := (∃ c, a = 3 c²) ∨ (R1Good a ∧ ¬ (∃ c, a = 5 c²) ∧ ¬ (∃ c, a = 15 c²))`. -/
def EvenCovered (a : ℕ) : Prop :=
  (∃ c : ℕ, a = 3 * c ^ 2) ∨ (R1Good a ∧ ¬ (∃ c : ℕ, a = 5 * c ^ 2) ∧ ¬ (∃ c : ℕ, a = 15 * c ^ 2))

/-- The condition (iii★) (copy of `PW.CondIIIstar`, with the definitions of this namespace). -/
def CondIIIstar' (a r m : ℕ) : Prop :=
  Even (Nat.gcd r m) →
    ∃ u : ℕ, 0 < u ∧ (∀ p : ℕ, p.Prime → p ∣ u → p ∣ 2 * a) ∧
      Nat.Coprime u (m / Nat.gcd r m) ∧
      (∀ p : ℕ, p.Prime → p ∣ a →
        (Nat.gcd r m * u).factorization p ≤ a.factorization p) ∧
      Odd (ell a (coprimePart a (Nat.gcd r m * u))) ∧
      Nat.Coprime (Nat.gcd r m * u) (ell a (coprimePart a (Nat.gcd r m * u))) ∧
      ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧
        β * u ≡ r / Nat.gcd r m [MOD m / Nat.gcd r m] ∧
        β * (Nat.gcd r m * u) ≡ 1 [MOD ell a (coprimePart a (Nat.gcd r m * u))] ∧
        jacobiSym (a : ℤ) β = 1

theorem condIIIstar'_iff {a r m : ℕ} : PW.CondIIIstar a r m ↔ CondIIIstar' a r m := Iff.rfl

/-- Theorem 1.8 of the paper (`thm:even`) for the bases in `EvenCovered`. -/
def Theorem18Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → EvenCovered a → Even (Nat.gcd r m) → CondH a r m → CondIIIstar' a r m →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-! ### Small facts on `AStruct`, the class (R1) and Lemma 7.7 on natural numbers -/

lemma astruct_of_not {a : ℕ} (ha : 0 < a) (h5 : ¬ ∃ c : ℕ, a = 5 * c ^ 2)
    (h15 : ¬ ∃ c : ℕ, a = 15 * c ^ 2) : AStruct a := by
  obtain ⟨s, b, hsb, hsq⟩ := Nat.sq_mul_squarefree a
  have hb0 : b ≠ 0 := by rintro rfl; simp at hsb; omega
  have hs0 : s ≠ 0 := hsq.ne_zero
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ≠ 3 ∧ p ≠ 5
  · obtain ⟨p, hp, hps, hp3, hp5⟩ := hex
    right; right
    refine ⟨p, hp, hp3, hp5, ?_⟩
    have h1 : s.factorization p = 1 := fact_one_of_sqf hsq hp hps
    have : a.factorization p = 2 * b.factorization p + 1 := by
      rw [← hsb, Nat.factorization_mul (pow_ne_zero 2 hb0) hs0, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, h1]
      simp
    exact ⟨b.factorization p, by omega⟩
  · push Not at hex
    have hsub : s.primeFactors ⊆ ({3, 5} : Finset ℕ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hps := Nat.dvd_of_mem_primeFactors hp
      by_cases h3 : p = 3
      · simp [h3]
      · have := hex p hpp hps h3
        simp [this]
    have hs15 : s ∣ 15 := by
      have h1 : ∏ p ∈ s.primeFactors, p ∣ ∏ p ∈ ({3, 5} : Finset ℕ), p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
      simpa using h1
    have hmem : s ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hs15, by norm_num⟩
    have hd : Nat.divisors 15 = {1, 3, 5, 15} := by decide
    rw [hd] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · left; exact ⟨b, by rw [← hsb, h]; ring⟩
    · right; left; exact ⟨b, by rw [← hsb, h]; ring⟩
    · exact absurd ⟨b, by rw [← hsb, h]; ring⟩ h5
    · exact absurd ⟨b, by rw [← hsb, h]; ring⟩ h15

lemma astruct_of_evenCovered {a : ℕ} (ha : 0 < a) (h : EvenCovered a) : AStruct a := by
  rcases h with ⟨c, hc⟩ | ⟨-, h5, h15⟩
  · right; left; exact ⟨c, hc⟩
  · exact astruct_of_not ha h5 h15

/-- Lemma 7.7, for a natural representative `t` of the class. -/
lemma lemma77_nat (h94 : Res94) {a q t : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hA : AStruct a)
    (htq : Nat.Coprime t q) (hJ : jacobiSym (a : ℤ) t = 1)
    (hR1 : 3 ∣ q → (t % 3 = 1 ↔ t % 4 = 1)) :
    PW.RStarChi q (chiA a q hq hq0) (t : ℤ) := by
  refine lemma77 h94 hq hq0 hA (by rw [Int.gcd_natCast_natCast]; exact htq) ?_ ?_
  · rw [Int.cast_natCast, chiA_apply_nat hq hq0 htq, hJ]; simp
  · intro h3
    have := hR1 h3
    constructor
    · intro h
      unfold Int.ModEq at h ⊢
      have : t % 3 = 1 := by omega
      have h4 := this
      omega
    · intro h
      unfold Int.ModEq at h ⊢
      have : t % 4 = 1 := by omega
      omega

/-- For `a = 3 c²`, the class of `β` with `J(a | β) = 1` satisfies (R1). -/
lemma r1_of_three {a c β : ℕ} (hc : a = 3 * c ^ 2) (hβ : Nat.Coprime β (2 * a))
    (hJ : jacobiSym (a : ℤ) β = 1) : β % 3 = 1 ↔ β % 4 = 1 := by
  have hβ2 : Nat.Coprime β 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ
  have hβa : Nat.Coprime β a := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hβ
  have hβodd : Odd β := Nat.coprime_two_right.mp hβ2
  have hβ3 : Nat.Coprime β 3 :=
    Nat.Coprime.coprime_dvd_right (show 3 ∣ a from ⟨c ^ 2, hc⟩) hβa
  have hβc : Nat.Coprime c β :=
    (Nat.Coprime.coprime_dvd_right (show c ∣ a from ⟨3 * c, by rw [hc]; ring⟩) hβa).symm
  have hg : Int.gcd (c : ℤ) (β : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hβc
  have ha : (a : ℤ) = 3 * (c : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  rw [ha, jacobiSym.mul_left, jacobiSym.sq_one' hg, mul_one] at hJ
  have hm3 : β % 3 = 1 ∨ β % 3 = 2 := by
    have : β % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ β := Nat.dvd_of_mod_eq_zero h
      have := Nat.dvd_gcd h3 (dvd_refl 3)
      rw [hβ3.gcd_eq_one] at this
      omega
    omega
  have hm4 : β % 4 = 1 ∨ β % 4 = 3 := by
    rw [Nat.odd_iff] at hβodd; omega
  have hrec := jacobiSym.quadratic_reciprocity_if (a := 3) (b := β) (by norm_num) (by rw [Nat.odd_iff] at hβodd; exact hβodd)
  have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [e3] at hrec
  have hJβ3 : jacobiSym (β : ℤ) 3 = if β % 3 = 1 then 1 else -1 := by
    rw [show (3 : ℕ) = 3 from rfl, jacobiSym.mod_left]
    rcases hm3 with h | h
    · rw [show (β : ℤ) % ((3 : ℕ) : ℤ) = 1 by omega]; simp [h]
    · rw [show (β : ℤ) % ((3 : ℕ) : ℤ) = 2 by omega, jac_two_three_neg]; simp [h]
  rw [hJβ3] at hrec
  rcases hm4 with h4 | h4 <;> rcases hm3 with h3 | h3
  · simp [h4, h3]
  · exfalso
    rw [← hrec] at hJ
    simp [h4, h3] at hJ
  · exfalso
    rw [← hrec] at hJ
    simp [h4, h3] at hJ
  · simp [h4, h3]

end PW2a
