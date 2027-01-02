import Lake
open Lake DSL

-- The Lean files of the paper "Pseudoprimes in residue classes: the bases for which the conjecture of Pomerance and
-- Wagstaff holds, and a form of it for every base" (README.md of this folder). Lean v4.33.1 (lean-toolchain),
-- Mathlib 0df444a (lake-manifest.json): the versions of the repository's lean/ project and of the Prove2Me platform.
--
-- The existence results rest on the Prove2Me theorems of the paper's predecessor, which the repository builds in
-- lean/ (the library Vendor242 below takes its sources from ../../../../lean/vendor, the same files, without a copy),
-- and on the vendored platform theorem on Frobenius elements with its closure, in every-base/vendor-cheb/ (NOTICE). The platform's module
-- names (Definitions.*, Theorems.*, Proofs.*) are kept, so these libraries share their first components. A module
-- that two libraries claim is taken, by this version of Lake, from the library declared LAST: VendorCheb and
-- Bundles are declared after Vendor242 and list their modules one by one. The one module of that closure
-- that lean/vendor also has, Definitions.Def_P2M_Util, is taken from lean/vendor: the two sources differ only in the
-- nine-line attribution header of the lean/vendor copy.
--
-- Flat module names (PW*, Head_*): every file under its own name. Five modules of the existence chain are compiled
-- from build/ (derived by exist/tools/derive.py from the committed files of the same names, with the duplicated
-- definitions removed); the originals are compiled on their own by check.sh.
package «pw_residue_classes» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

-- platform sources: autoImplicit off, as on Prove2Me and in lean/
lean_lib «Vendor242» where
  srcDir := "../../../../lean/vendor"
  globs := #[.submodules `P2MRelease, .submodules `Definitions, .submodules `Theorems, .submodules `Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩]
lean_lib «VendorCheb» where
  srcDir := "every-base/vendor-cheb"
  globs := #[
    .one `Definitions.Def_FrobeniusDensity_BadPrimes,
    .one `Definitions.Def_FrobeniusDensity_ClassGroupLSeries,
    .one `Definitions.Def_FrobeniusDensity_DegOneAsymptotic,
    .one `Definitions.Def_FrobeniusDensity_PrimeSums,
    .one `Definitions.Def_LanglandsTunnell_NormClass,
    .one `Definitions.Def_NarrowRayClassGroup,
    .one `Definitions.Def_NumberField_CompletedRayL,
    .one `Definitions.Def_NumberField_EuclideanIdealLattice,
    .one `Definitions.Def_NumberField_NormResidueCharacter,
    .one `Definitions.Def_NumberField_PrimeNormSums,
    .one `Definitions.Def_NumberField_RayCharacterData,
    .one `Definitions.Def_TaylorWiles_Primes,
    .one `Proofs.Sol_Complex_exists_norm_le_of_continuousOn_of_exp_eq_of_tendsto,
    .one `Proofs.Sol_FrobeniusDensity_idealSum_ne_top,
    .one `Proofs.Sol_FrobeniusDensity_primeSum_toReal_add_log_isBigO,
    .one `Proofs.Sol_FrobeniusDensity_tailSum_le,
    .one `Proofs.Sol_FrobeniusDensity_tendsto_sub_one_mul_idealSum_test,
    .one `Proofs.Sol_M4aTorus_completedRayL_fe,
    .one `Proofs.Sol_NumberField_InfinitePlace_sign_norm_eq_prod_sign_embedding_of_isReal,
    .one `Proofs.Sol_NumberField_exists_continuousOn_exp_eq_rayClassLSeries,
    .one `Proofs.Sol_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one,
    .one `Proofs.Sol_NumberField_exists_forall_le_tsum_absNorm_rpow_neg_of_isCyclotomicExtension,
    .one `Proofs.Sol_NumberField_exists_prime_absNorm_eq_and_apply_eq_pow_of_isCyclotomicExtension,
    .one `Proofs.Sol_NumberField_exists_prime_isArithFrobAt_of_isCyclotomicExtension,
    .one `Proofs.Sol_NumberField_exists_prime_isArithFrobAt_of_isGalois,
    .one `Proofs.Sol_NumberField_ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one,
    .one `Theorems.Thm_Complex_exists_norm_le_of_continuousOn_of_exp_eq_of_tendsto,
    .one `Theorems.Thm_FrobeniusDensity_idealSum_ne_top,
    .one `Theorems.Thm_FrobeniusDensity_primeSum_toReal_add_log_isBigO,
    .one `Theorems.Thm_FrobeniusDensity_tailSum_le,
    .one `Theorems.Thm_FrobeniusDensity_tendsto_sub_one_mul_idealSum_test,
    .one `Theorems.Thm_M4aTorus_completedRayL_fe,
    .one `Theorems.Thm_NumberField_InfinitePlace_sign_norm_eq_prod_sign_embedding_of_isReal,
    .one `Theorems.Thm_NumberField_exists_continuousOn_exp_eq_rayClassLSeries,
    .one `Theorems.Thm_NumberField_exists_differentiable_eq_rayClassLSeries_of_ne_one,
    .one `Theorems.Thm_NumberField_exists_forall_le_tsum_absNorm_rpow_neg_of_isCyclotomicExtension,
    .one `Theorems.Thm_NumberField_exists_prime_absNorm_eq_and_apply_eq_pow_of_isCyclotomicExtension,
    .one `Theorems.Thm_NumberField_exists_prime_isArithFrobAt_of_isCyclotomicExtension,
    .one `Theorems.Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois,
    .one `Theorems.Thm_NumberField_ncard_primesOver_eq_finrank_of_isCyclotomicExtension_of_absNorm_modEq_one]
  leanOptions := #[⟨`autoImplicit, false⟩]
lean_lib «Bundles» where
  srcDir := "every-base/statements"
  globs := #[.one `Definitions.Def_PomeranceWagstaff, .one `Definitions.Def_PomeranceWagstaffBases]
  leanOptions := #[⟨`autoImplicit, false⟩]

-- the paper's files (Lean's default options, as in the compiles recorded in the paper)
@[default_target]
lean_lib «Disproof» where
  globs := #[.one `PWStatement, .one `PWDisproof, .one `PWStableStatement, .one `PWBasesStatement]
@[default_target]
lean_lib «Exist» where
  srcDir := "exist"
  globs := #[
    .one `PWExistStatement,
    .one `PWExistOne,
    .one `PWExistOdd,
    .one `PWExist2aStatement,
    .one `PWExist2bStatement,
    .one `PWExist2bStatement78,
    .one `PWExist2bModuli,
    .one `PWExist2bChain,
    .one `PWExist2bOdd,
    .one `PWExist2b78Aux,
    .one `PWExist2b78Main,
    .one `PWExist3Statement,
    .one `PWExist3,
    .one `PWExist4Statement,
    .one `PWExist4]
@[default_target]
lean_lib «EveryBase» where
  srcDir := "every-base"
  globs := #[
    .one `PWChebDegree,
    .one `PWChebAuto,
    .one `PWChebFrob,
    .one `PWChebMain,
    .one `PWRes1,
    .one `PWRes2,
    .one `PWRes3,
    .one `PWRes4,
    .one `PWAux1,
    .one `PWAux2,
    .one `PWOdd,
    .one `PWSign,
    .one `PWC7,
    .one `PWC7b,
    .one `PWT7,
    .one `PWT11,
    .one `PWEven1,
    .one `PWEven2,
    .one `PWAll,
    .one `PWNec,
    .one `Head_residues_with_character,
    .one `Head_seeds_every_modulus,
    .one `Head_multipliers_with_character,
    .one `Head_odd_classes_count,
    .one `Head_even_classes_count,
    .one `Head_counts_of_inputs,
    .one `Head_necessity,
    .one `Head_stable_conditions,
    .one `Head_bases_criterion,
    .one `Head_characterization,
    .one `Head_pw_conjecture_bases,
    .one `Head_stable_form]
@[default_target]
lean_lib «Checks» where
  srcDir := "every-base/checks"
  globs := #[.one `Check5a, .one `Check5b, .one `Control5b, .one `Axioms5cd, .one `Control5cd, .one `Control5cd_falsity]
@[default_target]
lean_lib «Derived» where
  srcDir := "build"
  globs := #[.one `PWExist2bProp74, .one `PWExist2b78, .one `PWExist2a, .one `PWBases, .one `PWStable, .one `PWExistR1]
