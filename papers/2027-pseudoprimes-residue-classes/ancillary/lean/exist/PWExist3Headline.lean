/-! ## The headline theorems (stage 3): instantiation of the hypotheses by the accepted theorems of paper 242 and the stage-2b theorems

The four statements of `PWExist3Statement.lean` (namespace `PW3`) are the same propositions as the theorems proved above in the
namespace `PW2a` (about the definitions of `PWExist2aStatement`) and in the namespace `PW` (about the definitions of `PWStatement.lean`, `PWStable.lean` and `PWBases.lean`):
the definitions of `PW3`, `PW2a` and `PW` are copies of one another, with the same text (`README-3.md`), so that the identifications below
are by unfolding the definitions (`exact`). -/

namespace PW3

/-- **Theorem 1.8 of the paper for the covered bases** (`EvenCovered a`).  Rests on `PW.prop74` (stage 2b, from 242's `p246f_general` chain, edited
for even `m`), `PW.lemma78` (stage 2b, from `lemma_9_6_square_multiplier`'s helpers) and `LarsenShiftedCarmichael.lemma_9_4_residues`. -/
theorem theorem18Covered : Theorem18Covered := by
  intro a r m ha hm hcov hev hH hIII
  exact PW2a.theorem18Covered_of PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues a r m ha hm hcov hev hH hIII

/-- **Theorem 1.1(a) of the paper and the printed conjecture, for the bases with `BaseCondition a` and `R1Good a`.** -/
theorem theorem11aCovered : Theorem11aCovered := by
  intro a ha hB hR
  refine ⟨fun r m hm hPW => ?_, ?_⟩
  · exact PW2a.thm11a_count PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm hB hR hPW
  · exact PW2a.thm11a_infinite PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hB hR

/-- **The stable form, for the `OddCovered` and `EvenCovered` bases.** -/
theorem stableFormCovered : StableFormCovered := by
  intro a r m ha hm hodd hev
  exact PW2a.stable_form PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm hodd hev

/-- **Proposition 10.1 of the paper, for every base.** -/
theorem prop101 : Prop101 := by
  intro a m r n₁ ha hm hn₁r hn₁ ε hε
  exact PW2a.prop101 PW.prop74 ha hm hn₁r hn₁ ε hε

/-! ### Controls -/

lemma no_mul_sq {a k : ℕ} (hk : 0 < k) (h : ∀ c ≤ a, k * c ^ 2 ≠ a) : ¬ ∃ c : ℕ, a = k * c ^ 2 := by
  rintro ⟨c, hc⟩
  have hca : c ≤ a := by
    have : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
    rw [hc]
    calc c ≤ c ^ 2 := this
      _ ≤ k * c ^ 2 := Nat.le_mul_of_pos_left _ hk
  exact h c hca hc.symm

lemma cp_2_2 : coprimePart 2 2 = 1 := by decide +kernel
lemma cp_2_1 : coprimePart 2 1 = 1 := by decide +kernel
lemma ell_2_1 : ell 2 1 = 1 := by
  unfold ell
  exact orderOf_eq_one_iff.mpr (by decide +kernel)

lemma r1good_2 : R1Good 2 := ⟨2, 1, le_refl _, one_pos, by norm_num, Or.inl (by decide)⟩
lemma r1good_16 : R1Good 16 := ⟨2, 4, by norm_num, by norm_num, by norm_num, Or.inl (by decide)⟩

lemma not_r1good_11 : ¬ R1Good 11 := by
  rintro ⟨b, e, hb, he, hbe, hcase⟩
  have hb11 : b ≤ 11 := by
    have : b ≤ b ^ e := Nat.le_self_pow he.ne' b
    omega
  have he3 : e ≤ 3 := by
    by_contra h
    push Not at h
    have h1 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h2 : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
    omega
  interval_cases b <;> interval_cases e <;> simp_all <;> omega

/-- **The printed conjecture of Pomerance and Wagstaff for base 2, in every residue class** (`2 ∈ 𝓑`, `R1Good 2`). -/
theorem corollary_base2 : Corollary_base2 := by
  have h := theorem11aCovered 2 (le_refl _) PW.control_BaseCondition_true.1 r1good_2
  exact ⟨h.2, h.1⟩

theorem control_EvenCovered_true : Control_EvenCovered_true := by
  refine ⟨?_, Or.inl ⟨1, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ?_⟩
  · exact Or.inr ⟨r1good_2, no_mul_sq (by norm_num) (by decide), no_mul_sq (by norm_num) (by decide)⟩
  · exact Or.inr ⟨r1good_16, no_mul_sq (by norm_num) (by decide), no_mul_sq (by norm_num) (by decide)⟩

theorem control_EvenCovered_false : Control_EvenCovered_false := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨-, h5, -⟩)
    · exact no_mul_sq (by norm_num) (by decide) h
    · exact h5 ⟨1, by norm_num⟩
  · rintro (h | ⟨-, -, h15⟩)
    · exact no_mul_sq (by norm_num) (by decide) h
    · exact h15 ⟨1, by norm_num⟩
  · rintro (h | ⟨h11, -, -⟩)
    · exact no_mul_sq (by norm_num) (by decide) h
    · exact not_r1good_11 h11

theorem control_hyp_18 : Control_hyp_18 := by
  refine ⟨Or.inr ⟨r1good_2, no_mul_sq (by norm_num) (by decide), no_mul_sq (by norm_num) (by decide)⟩,
    by rw [show Nat.gcd 0 2 = 2 by norm_num]; decide, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 0 2 = 2 by norm_num, cp_2_2, ell_2_1]
    norm_num
  · unfold CondIIIstar
    rw [show Nat.gcd 0 2 = 2 by norm_num]
    intro _
    refine ⟨1, by norm_num, fun p hp hpu => ?_, by norm_num, ?_, ?_, ?_, 1, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact absurd (Nat.dvd_one.mp hpu) hp.one_lt.ne'
    · intro p hp hpa
      have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpa
      subst h2
      simp [Nat.Prime.factorization_self Nat.prime_two]
    · rw [mul_one, cp_2_2, ell_2_1]; decide
    · rw [mul_one, cp_2_2, ell_2_1]; norm_num
    · exact Nat.modEq_one
    · rw [mul_one, cp_2_2, ell_2_1]; exact Nat.modEq_one
    · exact jacobiSym.one_right _

theorem control_hyp_11a : Control_hyp_11a := by
  refine ⟨PW.control_BaseCondition_true.1, r1good_2, PW.control_BaseCondition_false.1, not_r1good_11⟩

theorem control_pseudoprime : Control_pseudoprime := by
  refine ⟨PW2a.control_341, fun h => h.2.1 (by norm_num)⟩

theorem control_target : Control_target := by
  refine ⟨?_, ?_⟩
  · left
    refine ⟨by rw [show Nat.gcd 1 2 = 1 by norm_num]; decide, ?_, ?_⟩
    · unfold CondH
      rw [show Nat.gcd 1 2 = 1 by norm_num, cp_2_1, ell_2_1]
      norm_num
    · unfold CondG
      rw [show Nat.gcd 1 2 = 1 by norm_num, cp_2_1]
      norm_num
  · rintro (⟨h, -⟩ | ⟨-, hIII⟩)
    · exact h (by rw [show Nat.gcd 0 4 = 4 by norm_num]; decide)
    · obtain ⟨u, hu0, -, -, hG1, -⟩ := hIII (by rw [show Nat.gcd 0 4 = 4 by norm_num]; decide)
      have h1 := hG1 2 Nat.prime_two (dvd_refl 2)
      rw [show Nat.gcd 0 4 = 4 by norm_num] at h1
      have h4f : (4 : ℕ).factorization 2 = 2 := by
        have := congrArg (fun f => f 2) (Nat.factorization_pow 2 2)
        simpa [Nat.Prime.factorization_self Nat.prime_two] using this
      have h2 : (4 * u).factorization 2 = 2 + u.factorization 2 := by
        rw [Nat.factorization_mul (by norm_num) hu0.ne']
        simp [h4f]
      have h3 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
      omega

end PW3

#print axioms PW3.theorem18Covered
#print axioms PW3.theorem11aCovered
#print axioms PW3.stableFormCovered
#print axioms PW3.prop101
#print axioms PW3.corollary_base2
#print axioms PW3.control_EvenCovered_true
#print axioms PW3.control_EvenCovered_false
#print axioms PW3.control_hyp_18
#print axioms PW3.control_hyp_11a
#print axioms PW3.control_pseudoprime
#print axioms PW3.control_target
#print axioms PW2a.lemma77
#print axioms PW2a.reduc_even
#print axioms PW2a.core_even
