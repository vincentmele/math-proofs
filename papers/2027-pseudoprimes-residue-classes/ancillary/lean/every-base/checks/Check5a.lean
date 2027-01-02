import Theorems.Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois

-- 1. the vendored theorem and its axioms
#check @NumberField.exists_prime_isArithFrobAt_of_isGalois
#print axioms NumberField.exists_prime_isArithFrobAt_of_isGalois
#print axioms NumberField.exists_prime_isArithFrobAt_of_isCyclotomicExtension
#print axioms NumberField.exists_prime_absNorm_eq_and_apply_eq_pow_of_isCyclotomicExtension
#print axioms FrobeniusDensity.tailSum_le
#print axioms NumberField.exists_forall_le_tsum_absNorm_rpow_neg_of_isCyclotomicExtension
#print axioms FrobeniusDensity.primeSum_toReal_add_log_isBigO
#print axioms FrobeniusDensity.idealSum_ne_top
#print axioms FrobeniusDensity.tendsto_sub_one_mul_idealSum_test
#print axioms Complex.exists_norm_le_of_continuousOn_of_exp_eq_of_tendsto
#print axioms NumberField.InfinitePlace.sign_norm_eq_prod_sign_embedding_of_isReal
#print axioms NumberField.ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one
#print axioms NumberField.exists_differentiable_eq_rayClassLSeries_of_ne_one
#print axioms M4aTorus.completedRayL_fe
#print axioms NumberField.exists_continuousOn_exp_eq_rayClassLSeries

-- 2. the statement of the Prove2Me mission's stub (stubs/Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois.lean, after its `import Mathlib` and set_options), restated; proved by the vendored theorem
open NumberField

theorem Check5a_same_statement
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : L ≃ₐ[K] L) (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ (p : 𝓞 L) ∈ P ∧
      IsArithFrobAt ℤ σ P :=
  NumberField.exists_prime_isArithFrobAt_of_isGalois K L σ S

#print axioms Check5a_same_statement

-- 3. control (must fail): a theorem proved with `sorry` shows `sorryAx` in `#print axioms`, so the lines above would have shown it
theorem Check5a_control_sorry : False := sorry
#print axioms Check5a_control_sorry
