/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.Paper.pollack_brun_upper_corrected`, Prove2Me theorem bb79a02d-9587-5afd-b1d1-a5fe1d321222
  https://prove2.me/theorems/bb79a02d-9587-5afd-b1d1-a5fe1d321222
Submission 56aa9bd0-373b-4adf-8f18-665fbcd1254a by vincentmele,
  submitted 2026-12-22 01:37 UTC, accepted 2026-12-22 01:40 UTC.
Statement by vincentmele, published 2026-12-22 01:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 01:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_Paper_pollack_brun_upper_corrected`;
  30 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room proof of HughesCSP.Paper.pollack_brun_upper_corrected
-- (generalized Selberg/Brun upper-bound sieve with at most k+1 forbidden classes).
-- Written from Pollack (2020) Sections 2.4-2.5 and the uploaded Hughes Selberg/Mertens
-- infrastructure; no forbidden Shunia author file was read.
import Mathlib
import Definitions.Def_HughesCSP_TruncDefs
import Definitions.Def_HughesCSP_SS4Selberg
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Definitions.Def_HughesCSP_SS4UpperBoundSieve
import Definitions.Def_HughesCSP_SS4ForMathlibBasic
import Definitions.Def_HughesCSP_SelbergPackStmt
import Definitions.Def_HughesCSP_SelbergPackBridge
import Definitions.Def_HughesCSP_JointResidue1145
import Theorems.Thm_HughesCSP_JointResidue1145_siftedSum_eq
import Theorems.Thm_HughesCSP_JointResidue1145_abs_rem_le
import Theorems.Thm_HughesCSP_Sieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve
import Theorems.Thm_HughesCSP_SS4SelbergSieve_selberg_bound_muPlus
import Theorems.Thm_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum
import Theorems.Thm_HughesCSP_SS4SelbergSieve_selbergWeights_eq_zero
import Theorems.Thm_HughesCSP_Sieve_lambdaSquared_eq_zero_of_support
import Theorems.Thm_Aux_sum_pow_cardDistinctFactors_le_self_mul_log_pow
import Theorems.Thm_MertensTheorems_sum_log_div_prime_le
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product

set_option maxHeartbeats 2000000

open HughesCSP Finset
open scoped BigOperators ArithmeticFunction.omega Real

namespace PollackBrun

private lemma pack_fundamental (s : SelbergPack.SelbergSieve) :
    s.siftedSum ≤ s.totalMass / s.selbergBoundingSum +
      ∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 := by
  let t := SelbergPackBridge.toPack s
  change s.siftedSum ≤ s.totalMass / s.selbergBoundingSum + _
  have htX : t.totalMass = s.totalMass := rfl
  have htS : t.selbergBoundingSum = s.selbergBoundingSum := rfl
  have hs := Sieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve t.toSieve t.selbergUbSieve
  have hmain := SS4SelbergSieve.selberg_bound_simple_mainSum t
  have herr : t.errSum t.selbergMuPlus ≤
      ∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 := by
    dsimp only [Sieve.errSum]
    apply Finset.sum_le_sum
    intro d hd
    by_cases hle : (d : ℝ) ≤ s.level
    · rw [if_pos hle]
      have hμ := SS4SelbergSieve.selberg_bound_muPlus t d hd
      exact mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
    · rw [if_neg hle]
      have hzero : t.selbergMuPlus d = 0 := by
        dsimp only [SS4SelbergSieve.selbergMuPlus]
        apply Sieve.lambdaSquared_eq_zero_of_support t.selbergWeights s.level
        · intro k hk
          exact SS4SelbergSieve.selbergWeights_eq_zero t k hk
        · exact hle
      simp [hzero]
  -- finish
  calc s.siftedSum
      = t.toSieve.siftedSum := rfl
    _ ≤ t.totalMass * t.mainSum t.selbergUbSieve.μPlus + t.errSum t.selbergUbSieve.μPlus := hs
    _ = t.totalMass * t.mainSum t.selbergMuPlus + t.errSum t.selbergMuPlus := rfl
    _ = s.totalMass * s.selbergBoundingSum⁻¹ + t.errSum t.selbergMuPlus := by rw [hmain, htX, htS]
    _ ≤ s.totalMass * s.selbergBoundingSum⁻¹ +
          ∑ d ∈ s.prodPrimes.divisors,
            if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 :=
      add_le_add le_rfl herr
    _ = _ := by rw [div_eq_mul_inv]

end PollackBrun

namespace PollackBrun2

private noncomputable def wgt (a : ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  ∏ p ∈ U, a p / (1 - a p)

private lemma wgt_insert {a : ℕ → ℝ} {p : ℕ} {U : Finset ℕ} (hp : p ∉ U) :
    wgt a (insert p U) = (a p / (1 - a p)) * wgt a U := by
  simp [wgt, Finset.prod_insert hp]

private lemma sum_wgt_powerset (T : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ T, a p ≠ 1) :
    ∑ U ∈ T.powerset, wgt a U = ∏ p ∈ T, (1 - a p)⁻¹ := by
  induction T using Finset.induction_on with
  | empty => simp [wgt]
  | insert p T hp ih =>
      have haT : ∀ q ∈ T, a q ≠ 1 := fun q hq => ha q (Finset.mem_insert_of_mem hq)
      have hap : a p ≠ 1 := ha p (Finset.mem_insert_self p T)
      have hsub : (1 - a p) ≠ 0 := by intro h; apply hap; linarith
      have hpnot : ∀ U ∈ T.powerset, p ∉ U := by
        intro U hU h
        exact hp (Finset.mem_of_subset (Finset.mem_powerset.mp hU) h)
      have hins : ∑ U ∈ T.powerset, wgt a (insert p U)
          = (a p / (1 - a p)) * ∑ U ∈ T.powerset, wgt a U := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U hU
        rw [wgt_insert (hpnot U hU), mul_comm]
      rw [Finset.sum_powerset_insert hp, hins, ih haT, Finset.prod_insert hp]
      have hone : 1 + a p / (1 - a p) = (1 - a p)⁻¹ := by
        field_simp [hsub]
        ring
      calc ∏ q ∈ T, (1 - a q)⁻¹ + a p / (1 - a p) * ∏ q ∈ T, (1 - a q)⁻¹
          = (1 + a p / (1 - a p)) * ∏ q ∈ T, (1 - a q)⁻¹ := by ring
        _ = (1 - a p)⁻¹ * ∏ q ∈ T, (1 - a q)⁻¹ := by rw [hone]

private lemma sum_wgt_mul_log_powerset (T : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ T, a p ≠ 1) :
    ∑ U ∈ T.powerset, wgt a U * (∑ p ∈ U, Real.log p) =
      (∏ p ∈ T, (1 - a p)⁻¹) * (∑ p ∈ T, a p * Real.log p) := by
  induction T using Finset.induction_on with
  | empty => simp [wgt]
  | insert p T hp ih =>
      have haT : ∀ q ∈ T, a q ≠ 1 := fun q hq => ha q (Finset.mem_insert_of_mem hq)
      have hap : a p ≠ 1 := ha p (Finset.mem_insert_self p T)
      have hsub : (1 - a p) ≠ 0 := by intro h; apply hap; linarith
      have hpnot : ∀ U ∈ T.powerset, p ∉ U := by
        intro U hU h
        exact hp (Finset.mem_of_subset (Finset.mem_powerset.mp hU) h)
      have hsum : ∑ U ∈ (insert p T).powerset, wgt a U * (∑ q ∈ U, Real.log q) =
          ∑ U ∈ T.powerset, wgt a U * (∑ q ∈ U, Real.log q) +
          ∑ U ∈ T.powerset, wgt a (insert p U) * (∑ q ∈ insert p U, Real.log q) := by
        rw [Finset.sum_powerset_insert hp]
      have hins : ∑ U ∈ T.powerset, wgt a (insert p U) * (∑ q ∈ insert p U, Real.log q)
          = (a p / (1 - a p)) *
              (Real.log p * ∑ U ∈ T.powerset, wgt a U +
                ∑ U ∈ T.powerset, wgt a U * (∑ q ∈ U, Real.log q)) := by
        have hterm : ∀ U ∈ T.powerset,
            wgt a (insert p U) * (∑ q ∈ insert p U, Real.log q)
              = (a p / (1 - a p)) *
                  (wgt a U * Real.log p + wgt a U * (∑ q ∈ U, Real.log q)) := by
          intro U hU
          rw [wgt_insert (hpnot U hU), Finset.sum_insert (hpnot U hU)]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [← Finset.sum_mul]
        ring
      rw [hsum, hins, ih haT, sum_wgt_powerset T a haT]
      have hprod : ∏ q ∈ insert p T, (1 - a q)⁻¹ = (1 - a p)⁻¹ * ∏ q ∈ T, (1 - a q)⁻¹ := by
        rw [Finset.prod_insert hp]
      have hsumT : ∑ q ∈ insert p T, a q * Real.log q = a p * Real.log p + ∑ q ∈ T, a q * Real.log q := by
        rw [Finset.sum_insert hp]
      rw [hprod, hsumT]
      field_simp [hsub]
      ring

end PollackBrun2

namespace PollackBrun3

private lemma product_squarefree' (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
  · intro p hp
    exact (hS p hp).squarefree

private lemma sum_divisors_eq_sum_powerset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, f d =
      ∑ U ∈ S.powerset, f (∏ p ∈ U, p) := by
  classical
  set P := ∏ p ∈ S, p with hPdef
  have hP0 : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hS p hp).ne_zero
  have hPsq : Squarefree P := product_squarefree' S hS
  have hPf : P.primeFactors = S := Nat.primeFactors_prod hS
  symm
  apply Finset.sum_bij (fun (U : Finset ℕ) (_ : U ∈ S.powerset) => ∏ p ∈ U, p)
  · intro U hU
    rw [Nat.mem_divisors]
    refine ⟨?_, hP0⟩
    rw [hPdef]
    exact Finset.prod_dvd_prod_of_subset U S (fun p => p) (Finset.mem_powerset.mp hU)
  · intro U1 hU1 U2 hU2 heq
    have hs1 : ∀ p ∈ U1, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hU1 hp)
    have hs2 : ∀ p ∈ U2, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hU2 hp)
    have hf1 := Nat.primeFactors_prod hs1
    have hf2 := Nat.primeFactors_prod hs2
    -- primeFactors of equal products
    rw [← hf1, ← hf2, heq]
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hsq : Squarefree d := hPsq.squarefree_of_dvd hd.1
    have hsub : d.primeFactors ⊆ S := by
      intro p hp
      have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hd.1
      have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpP, hP0⟩
      rwa [hPf] at hmem
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro U hU
    rfl

end PollackBrun3

namespace PollackBrun4

#check HughesCSP.Aux.prod_factors_of_mult
#check HughesCSP.Sieve.selbergTerms_apply
#check ArithmeticFunction.prodPrimeFactors_apply
#check HughesCSP.JointResidue1145.nuFun
#check HughesCSP.JointResidue1145.residueSieve
#check HughesCSP.JointResidue1145.product_squarefree

private noncomputable def zmodSet (p : ℕ) (A : Finset ℕ) : Finset (ZMod p) :=
  A.image (fun r : ℕ => (r : ZMod p))

private lemma card_zmodSet_of_subset_range {p : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range p) :
    (zmodSet p A).card = A.card := by
  rw [zmodSet, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have hap : a < p := Finset.mem_range.mp (hA ha)
  have hbp : b < p := Finset.mem_range.mp (hA hb)
  have hv := congrArg ZMod.val hab
  simpa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] using hv

private lemma mem_zmodSet_iff {p : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range p) {n : ℕ} :
    (n : ZMod p) ∈ zmodSet p A ↔ n % p ∈ A := by
  constructor
  · intro h
    rw [zmodSet, Finset.mem_image] at h
    rcases h with ⟨a, haA, haeq⟩
    have hap : a < p := Finset.mem_range.mp (hA haA)
    have hv := congrArg ZMod.val haeq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hap] at hv
    rwa [← hv]
  · intro h
    rw [zmodSet, Finset.mem_image]
    refine ⟨n % p, h, ?_⟩
    exact ZMod.natCast_mod n p

end PollackBrun4

namespace PollackBrun5

variable {S : Finset ℕ} {hS : ∀ p ∈ S, p.Prime}
  {Ω : (p : ℕ) → Finset (ZMod p)}
  {hpos : ∀ p ∈ S, 0 < (Ω p).card} {hlt : ∀ p ∈ S, (Ω p).card < p}
  {A B : ℕ} {D : ℝ} {hD : 1 ≤ D}

private noncomputable def rs := JointResidue1145.residueSieve S hS Ω hpos hlt A B D hD

private lemma nu_prime {p : ℕ} (hp : p.Prime) :
    (rs (S := S) (hS := hS) (Ω := Ω) (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := D) (hD := hD)).nu p =
      ((Ω p).card : ℝ) / (p : ℝ) := by
  simp [rs, JointResidue1145.residueSieve, JointResidue1145.nuFun,
    ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

private lemma prod_factors_nu {l : ℕ} (hl : Squarefree l) :
    (rs (S := S) (hS := hS) (Ω := Ω) (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := D) (hD := hD)).nu l =
      ∏ p ∈ l.primeFactors, (rs (S := S) (hS := hS) (Ω := Ω) (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := D) (hD := hD)).nu p := by
  exact (HughesCSP.Aux.prod_factors_of_mult _ (rs (S := S) (hS := hS) (Ω := Ω) (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := D) (hD := hD)).nu_mult hl).symm

private lemma selbergTerms_prod {U : Finset ℕ} (hU : U ⊆ S) :
    (rs (S := S) (hS := hS) (Ω := Ω) (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := D) (hD := hD)).selbergTerms (∏ p ∈ U, p) =
      ∏ p ∈ U, (((Ω p).card : ℝ) / (p : ℝ)) / (1 - ((Ω p).card : ℝ) / (p : ℝ)) := by
  -- use SS4 Sieve selbergTerms_apply via bridge
  set s := rs (S := S) (hS := hS) (Ω := Ω) (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := D) (hD := hD)
  let t := SelbergPackBridge.toPack s
  have hkey : s.selbergTerms (∏ p ∈ U, p) =
      t.toSieve.selbergTerms (∏ p ∈ U, p) := rfl
  rw [hkey, HughesCSP.Sieve.selbergTerms_apply]
  have hUprime : ∀ p ∈ U, p.Prime := fun p hp => hS p (hU hp)
  have hsq : Squarefree (∏ p ∈ U, p) := JointResidue1145.product_squarefree U hUprime
  have hpf : (∏ p ∈ U, p).primeFactors = U := Nat.primeFactors_prod hUprime
  have hnu_l : t.toSieve.nu (∏ p ∈ U, p) =
      ∏ p ∈ U, t.toSieve.nu p := by
    have h := (HughesCSP.Aux.prod_factors_of_mult t.toSieve.nu t.toSieve.nu_mult hsq).symm
    simpa [hpf] using h
  rw [hnu_l, hpf, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have htnu : t.toSieve.nu p = s.nu p := rfl
  rw [htnu]
  have hsp : s.nu p = ((Ω p).card : ℝ) / (p : ℝ) := nu_prime (hS p (hU hp))
  rw [hsp, div_eq_mul_inv]
  ring

end PollackBrun5

namespace PollackDev6

private lemma selbergBoundingSum_eq
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (A B z : ℕ) (hz : 2 ≤ z) :
    let hD : 1 ≤ (z : ℝ) ^ 2 := by
      have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
    let s := JointResidue1145.residueSieve S hS Ω hpos hlt A B ((z : ℝ) ^ 2) hD
    s.selbergBoundingSum =
      ∑ U ∈ S.powerset,
        if (∏ p ∈ U, p) ≤ z then
          PollackBrun2.wgt (fun p => ((Ω p).card : ℝ) / (p : ℝ)) U
        else 0 := by
  intro hD s
  have hprodP : s.prodPrimes = ∏ p ∈ S, p := rfl
  have hlevel : s.level = (z : ℝ) ^ 2 := rfl
  unfold SelbergPack.SelbergSieve.selbergBoundingSum
  rw [hprodP]
  rw [PollackBrun3.sum_divisors_eq_sum_powerset S hS
    (fun l => if ((l ^ 2 : ℕ) : ℝ) ≤ s.level then s.selbergTerms l else 0)]
  apply Finset.sum_congr rfl
  intro U hU
  have hUse : U ⊆ S := Finset.mem_powerset.mp hU
  have hlpos : 0 < ∏ p ∈ U, p := by
    apply Finset.prod_pos
    intro p hp
    exact (hS p (hUse hp)).pos
  have hiff : (((∏ p ∈ U, p) ^ 2 : ℕ) : ℝ) ≤ s.level ↔ (∏ p ∈ U, p) ≤ z := by
    rw [hlevel]
    have hsq : (∏ p ∈ U, p) ^ 2 ≤ z ^ 2 ↔ (∏ p ∈ U, p) ≤ z := by
      constructor
      · intro h
        by_contra hcon
        push Not at hcon
        have hlt : z ^ 2 < (∏ p ∈ U, p) ^ 2 := Nat.pow_lt_pow_left hcon (by norm_num)
        omega
      · intro h
        exact Nat.pow_le_pow_left h 2
    have hcast : (((∏ p ∈ U, p) ^ 2 : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 ↔
        (∏ p ∈ U, p) ^ 2 ≤ z ^ 2 := by
      norm_cast
    exact hcast.trans hsq
  by_cases hcond : (∏ p ∈ U, p) ≤ z
  · rw [if_pos (hiff.mpr hcond), if_pos hcond]
    have hterm := PollackBrun5.selbergTerms_prod (S := S) (hS := hS) (Ω := Ω)
      (hpos := hpos) (hlt := hlt) (A := A) (B := B) (D := (z : ℝ) ^ 2) (hD := hD) (U := U) hUse
    -- hterm matches s.selbergTerms with PollackBrun5.rs
    exact hterm
  · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]

end PollackDev6

namespace PollackDev6

open PollackBrun2

private lemma wgt_nonneg {S : Finset ℕ} {a : ℕ → ℝ} (ha0 : ∀ p ∈ S, 0 ≤ a p)
    (ha1 : ∀ p ∈ S, a p < 1) {U : Finset ℕ} (hU : U ⊆ S) : 0 ≤ wgt a U := by
  apply Finset.prod_nonneg
  intro p hp
  have h0 := ha0 p (hU hp)
  have h1 := ha1 p (hU hp)
  have hden : 0 < 1 - a p := by linarith
  exact div_nonneg h0 (le_of_lt hden)

private lemma wgt_pos {S : Finset ℕ} {a : ℕ → ℝ} (ha0 : ∀ p ∈ S, 0 < a p)
    (ha1 : ∀ p ∈ S, a p < 1) {U : Finset ℕ} (hU : U ⊆ S) : 0 < wgt a U := by
  apply Finset.prod_pos
  intro p hp
  have h0 := ha0 p (hU hp)
  have h1 := ha1 p (hU hp)
  have hden : 0 < 1 - a p := by linarith
  exact div_pos h0 hden

private lemma log_prod_nat_eq_sum (U : Finset ℕ) (hU : ∀ p ∈ U, 0 < p) :
    Real.log ((∏ p ∈ U, p : ℕ) : ℝ) = ∑ p ∈ U, Real.log (p : ℝ) := by
  have hcast : ((∏ p ∈ U, p : ℕ) : ℝ) = ∏ p ∈ U, (p : ℝ) := by push_cast; rfl
  rw [hcast]
  apply Real.log_prod
  intro p hp
  exact_mod_cast (ne_of_gt (hU p hp))

private lemma lower_bound_of_split
    (S T : Finset ℕ) (hTS : T ⊆ S)
    (hSprime : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℝ) (ha0 : ∀ p ∈ S, 0 ≤ a p) (ha1 : ∀ p ∈ S, a p < 1)
    (z : ℕ) (hz : 1 < z) (M : ℝ) (hM : 0 < M)
    (hmarkov : ∑ p ∈ T, a p * Real.log (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (z : ℝ))
    (hlarge : ∏ p ∈ S \ T, (1 - a p)⁻¹ ≤ M) :
    (1 / (2 * M)) * ∏ p ∈ S, (1 - a p)⁻¹ ≤
      ∑ U ∈ S.powerset,
        (if ((∏ p ∈ U, p : ℕ) ≤ z) then wgt a U else 0) := by
  have hzR : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hzlog : 0 < Real.log (z : ℝ) := Real.log_pos hzR
  have hnonneg (U : Finset ℕ) (hU : U ⊆ S) : 0 ≤ wgt a U := wgt_nonneg ha0 ha1 hU
  set B : ℝ := ∏ p ∈ S, (1 - a p)⁻¹
  set BT : ℝ := ∏ p ∈ T, (1 - a p)⁻¹
  set BL : ℝ := ∏ p ∈ S \ T, (1 - a p)⁻¹
  have hsplit : B = BT * BL := by
    dsimp [B, BT, BL]
    rw [← Finset.prod_sdiff hTS]
    ring
  have hBTnonneg : 0 ≤ BT := by
    apply Finset.prod_nonneg
    intro p hp
    have hpos : 0 < 1 - a p := by linarith [ha1 p (hTS hp)]
    positivity
  have hBLnonneg : 0 ≤ BL := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S := Finset.mem_sdiff.mp hp |>.1
    have hpos : 0 < 1 - a p := by linarith [ha1 p hpS]
    positivity
  set bad : ℝ := ∑ U ∈ T.powerset,
      (if (z < (∏ p ∈ U, p : ℕ)) then wgt a U else 0)
  have hbad_le : bad ≤ (1 / 2 : ℝ) * BT := by
    have h1 : bad ≤ (1 / Real.log (z : ℝ)) *
        ∑ U ∈ T.powerset, wgt a U * (∑ p ∈ U, Real.log (p : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U hU
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hUS : U ⊆ S := fun p hp => hTS (hUT hp)
      by_cases hgt : z < (∏ p ∈ U, p : ℕ)
      · rw [if_pos hgt]
        have hprodpos : (0 : ℝ) < ((∏ p ∈ U, p : ℕ) : ℝ) := by
          exact_mod_cast (by
            apply Finset.prod_pos
            intro p hp
            exact (hSprime p (hUS hp)).pos)
        have hlogprod : Real.log ((∏ p ∈ U, p : ℕ) : ℝ) = ∑ p ∈ U, Real.log (p : ℝ) := by
          apply log_prod_nat_eq_sum
          intro p hp
          exact (hSprime p (hUS hp)).pos
        have hlog_ge : 1 ≤ Real.log ((∏ p ∈ U, p : ℕ) : ℝ) / Real.log (z : ℝ) := by
          rw [le_div_iff₀ hzlog, one_mul]
          have hzlt : (z : ℝ) < ((∏ p ∈ U, p : ℕ) : ℝ) := by exact_mod_cast hgt
          exact Real.log_le_log (by positivity) (le_of_lt hzlt)
        have hw : 0 ≤ wgt a U := hnonneg U hUS
        calc wgt a U ≤ wgt a U * (Real.log ((∏ p ∈ U, p : ℕ) : ℝ) / Real.log (z : ℝ)) := by
              calc wgt a U = wgt a U * 1 := by ring
                _ ≤ wgt a U * (Real.log ((∏ p ∈ U, p : ℕ) : ℝ) / Real.log (z : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog_ge hw
          _ = (1 / Real.log (z : ℝ)) * (wgt a U * ∑ p ∈ U, Real.log (p : ℝ)) := by
              rw [hlogprod]; ring
      · rw [if_neg hgt]
        apply mul_nonneg (by positivity)
        apply mul_nonneg (hnonneg U hUS)
        apply Finset.sum_nonneg
        intro p hp
        have hpS := hUS hp
        exact Real.log_nonneg (by exact_mod_cast (hSprime p hpS).one_le)
    have h2 : ∑ U ∈ T.powerset, wgt a U * (∑ p ∈ U, Real.log (p : ℝ)) =
        BT * (∑ p ∈ T, a p * Real.log (p : ℝ)) := by
      apply sum_wgt_mul_log_powerset T a
      intro p hp
      exact ne_of_lt (ha1 p (hTS hp))
    rw [h2] at h1
    calc bad ≤ (1 / Real.log (z : ℝ)) * (BT * (∑ p ∈ T, a p * Real.log (p : ℝ))) := h1
      _ ≤ (1 / Real.log (z : ℝ)) * (BT * ((1 / 2 : ℝ) * Real.log (z : ℝ))) := by
          gcongr
      _ = (1 / 2 : ℝ) * BT := by field_simp [ne_of_gt hzlog]
  have hsmall_eq : ∑ U ∈ T.powerset,
        (if ((∏ p ∈ U, p : ℕ) ≤ z) then wgt a U else 0) = BT - bad := by
    dsimp [bad, BT]
    have hBTsum : ∑ U ∈ T.powerset, wgt a U = BT := by
      apply sum_wgt_powerset T a
      intro p hp
      exact ne_of_lt (ha1 p (hTS hp))
    have hterm : ∀ U : Finset ℕ,
        (if ((∏ p ∈ U, p : ℕ) ≤ z) then wgt a U else 0) =
          wgt a U - (if (z < (∏ p ∈ U, p : ℕ)) then wgt a U else 0) := by
      intro U
      by_cases h : z < (∏ p ∈ U, p : ℕ)
      · have hle : ¬ ((∏ p ∈ U, p : ℕ) ≤ z) := by omega
        rw [if_neg hle, if_pos h]; ring
      · have hle : ((∏ p ∈ U, p : ℕ) ≤ z) := by omega
        rw [if_pos hle, if_neg h]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hBTsum]
  have hfull_ge : ∑ U ∈ T.powerset,
        (if ((∏ p ∈ U, p : ℕ) ≤ z) then wgt a U else 0) ≤
      ∑ U ∈ S.powerset,
        (if ((∏ p ∈ U, p : ℕ) ≤ z) then wgt a U else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro U hU
      exact Finset.mem_powerset.mpr (fun p hp => hTS (Finset.mem_powerset.mp hU hp))
    · intro U hU hnotU
      by_cases hcond : ((∏ p ∈ U, p : ℕ) ≤ z)
      · rw [if_pos hcond]
        exact hnonneg U (Finset.mem_powerset.mp hU)
      · rw [if_neg hcond]
  calc (1 / (2 * M)) * B = (1 / (2 * M)) * (BT * BL) := by rw [hsplit]
    _ ≤ (1 / 2 : ℝ) * BT := by
        have hBLM : BL ≤ M := hlarge
        have h1 : (1 / (2 * M)) * (BT * BL) ≤ (1 / (2 * M)) * (BT * M) := by
          gcongr
        have h2 : (1 / (2 * M)) * (BT * M) = (1 / 2 : ℝ) * BT := by
          field_simp [ne_of_gt hM]
        linarith
    _ ≤ BT - bad := by linarith
    _ = _ := hsmall_eq.symm
    _ ≤ _ := hfull_ge

end PollackDev6

namespace PollackDev7

private lemma primesLE_eq_range (n : ℕ) : Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp [Nat.mem_primesLE, Nat.lt_succ_iff]

private lemma mertens_product_upper :
    ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧
      ∀ (z : ℕ), Z0 ≤ (z : ℝ) →
        ∏ p ∈ Nat.primesLE z, (1 - (1 : ℝ) / (p : ℝ)) ≤ C / Real.log (z : ℝ) := by
  let L : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have ht := ArtinPrimitiveRoots.mertens_product
  have hev : ∀ᶠ y in Filter.atTop,
      ArtinPrimitiveRoots.mertensProduct y * Real.log y ≤ L + 1 := by
    have hball : ∀ᶠ y in Filter.atTop,
        dist (ArtinPrimitiveRoots.mertensProduct y * Real.log y) L < 1 :=
      ht.eventually (Metric.ball_mem_nhds L zero_lt_one)
    filter_upwards [hball] with y hy
    have hdist : ArtinPrimitiveRoots.mertensProduct y * Real.log y < L + 1 := by
      have habs : |ArtinPrimitiveRoots.mertensProduct y * Real.log y - L| < 1 := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp hy
      have hlt := (abs_lt.mp habs).2
      linarith
    exact le_of_lt hdist
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨L + 1, max 2 (max Y0 2), by positivity, le_max_left _ _, ?_⟩
  intro z hz
  have hz2 : (2 : ℝ) ≤ z := le_trans (le_max_left _ _) hz
  have hYz : Y0 ≤ (z : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hprod : ArtinPrimitiveRoots.mertensProduct (z : ℝ) =
      ∏ p ∈ Nat.primesLE z, (1 - (1 : ℝ) / (p : ℝ)) := by
    simp [ArtinPrimitiveRoots.mertensProduct, primesLE_eq_range, Nat.floor_natCast]
  have hle : ArtinPrimitiveRoots.mertensProduct (z : ℝ) * Real.log (z : ℝ) ≤ L + 1 := hY0 _ hYz
  rw [hprod] at hle
  rw [div_eq_mul_inv]
  calc ∏ p ∈ Nat.primesLE z, (1 - (1 : ℝ) / (p : ℝ))
      ≤ (L + 1) / Real.log (z : ℝ) := (le_div_iff₀ hlogz).mpr hle
    _ = (L + 1) * (Real.log (z : ℝ))⁻¹ := by rw [div_eq_mul_inv]

private lemma sum_log_div_nat_primesLE {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (N : ℝ) + (Real.log 4 + 4) := by
  have h := MertensTheorems.sum_log_div_prime_le hN
  rw [primesLE_eq_range]
  simpa using h

end PollackDev7

namespace PollackDev8

#check List.card_toFinset
#check List.toFinset_card_of_nodup
#check Multiset.toFinset_card_of_nodup
#check Nat.toFinset_factors
#check Squarefree.nodup_primeFactorsList

private lemma omega_eq_card_primeFactors {d : ℕ} (hd : Squarefree d) :
    ω d = d.primeFactors.card := by
  have hd0 : d ≠ 0 := hd.ne_zero
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]
  -- goal dedup length = toFinset card? maybe card_toFinset = dedup.length

end PollackDev8

namespace PollackDev9

private lemma remainder_le
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Ω' : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω' p).card) (hlt : ∀ p ∈ S, (Ω' p).card < p)
    (A B z : ℕ) (hz : 2 ≤ z) (k : ℕ)
    (hcard : ∀ p ∈ S, (Ω' p).card ≤ k + 1) :
    let hD : 1 ≤ (z : ℝ) ^ 2 := by
      have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
    let s := JointResidue1145.residueSieve S hS Ω' hpos hlt A B ((z : ℝ) ^ 2) hD
    (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) ≤
      (2 : ℝ) ^ (3 * (k + 1)) * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) := by
  intro hD s
  let P : ℕ := ∏ p ∈ S, p
  have hPprod : s.prodPrimes = P := rfl
  have hP0 : P ≠ 0 := by
    dsimp [P]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hS p hp).ne_zero
  have hPsq : Squarefree P := JointResidue1145.product_squarefree S hS
  have hPpf : P.primeFactors = S := Nat.primeFactors_prod hS
  have hlevel : s.level = (z : ℝ) ^ 2 := rfl
  -- bound each term
  have hterm : ∀ d ∈ s.prodPrimes.divisors,
      (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) ≤
        if (d : ℝ) ≤ (z : ℝ) ^ 2 then ((3 * (k + 1) : ℕ) : ℝ) ^ ω d else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    by_cases hdle : (d : ℝ) ≤ s.level
    · rw [if_pos hdle]
      have hdle2 : (d : ℝ) ≤ (z : ℝ) ^ 2 := by simpa [hlevel] using hdle
      rw [if_pos hdle2]
      have hdvdP : d ∣ P := by simpa [hPprod] using hdP
      have hsq : Squarefree d := hPsq.squarefree_of_dvd hdvdP
      have hrem := JointResidue1145.abs_rem_le S hS Ω' hpos hlt A B ((z : ℝ) ^ 2) hD
        (d := d) (by simpa [P] using hdvdP)
      have hsub : d.primeFactors ⊆ S := by
        intro p hp
        have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hdvdP
        have hmem : p ∈ P.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpP, hP0⟩
        rwa [hPpf] at hmem
      have hprodle : ∏ p ∈ d.primeFactors, ((Ω' p).card : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) ^ ω d := by
        rw [show ω d = d.primeFactors.card from PollackDev8.omega_eq_card_primeFactors hsq]
        rw [← Finset.prod_const]
        apply Finset.prod_le_prod
        · intro p hp
          exact_mod_cast Nat.zero_le _
        · intro p hp
          exact_mod_cast hcard p (hsub hp)
      have hrem2 : |s.rem d| ≤ ((k + 1 : ℕ) : ℝ) ^ ω d := hrem.trans hprodle
      have h3nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ ω d := by positivity
      calc (3 : ℝ) ^ ω d * |s.rem d|
          ≤ (3 : ℝ) ^ ω d * ((k + 1 : ℕ) : ℝ) ^ ω d :=
            mul_le_mul_of_nonneg_left hrem2 h3nonneg
        _ = ((3 * (k + 1) : ℕ) : ℝ) ^ ω d := by
            norm_cast
            rw [mul_pow]
    · rw [if_neg hdle]
      have hdle2 : ¬ ((d : ℝ) ≤ (z : ℝ) ^ 2) := by simpa [hlevel] using hdle
      rw [if_neg hdle2]
  have hsum1 :
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) ≤
      ∑ d ∈ P.divisors,
        if (d : ℝ) ≤ (z : ℝ) ^ 2 then ((3 * (k + 1) : ℕ) : ℝ) ^ ω d else 0 := by
    have hrewrite : ∑ d ∈ s.prodPrimes.divisors,
        (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) =
        ∑ d ∈ P.divisors,
        (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) := by
      simp [hPprod]
    rw [hrewrite]
    apply Finset.sum_le_sum
    intro d hd
    exact hterm d (by simpa [hPprod] using hd)
  have hpow := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow
    (P := P) (h := 3 * (k + 1)) ((z : ℝ) ^ 2) (by
      have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith [sq_nonneg (z : ℝ)]) hPsq
  have hpow' : (∑ d ∈ P.divisors,
        if (d : ℝ) ≤ (z : ℝ) ^ 2 then ((3 * (k + 1) : ℕ) : ℝ) ^ ω d else 0) ≤
      (z : ℝ) ^ 2 * (1 + Real.log ((z : ℝ) ^ 2)) ^ (3 * (k + 1)) := by
    simpa using hpow
  refine hsum1.trans (hpow'.trans ?_)
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hz)
  have hzlog : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hzR
  have hlogle : 1 + Real.log ((z : ℝ) ^ 2) ≤ 2 * (1 + Real.log (z : ℝ)) := by
    rw [Real.log_pow]; push_cast; nlinarith
  have hbase : 0 ≤ 1 + Real.log ((z : ℝ) ^ 2) := by
    rw [Real.log_pow]; push_cast; nlinarith
  have hpowle : (1 + Real.log ((z : ℝ) ^ 2)) ^ (3 * (k + 1)) ≤
      (2 * (1 + Real.log (z : ℝ))) ^ (3 * (k + 1)) := by
    exact pow_le_pow_left₀ hbase hlogle _
  calc (z : ℝ) ^ 2 * (1 + Real.log ((z : ℝ) ^ 2)) ^ (3 * (k + 1))
      ≤ (z : ℝ) ^ 2 * (2 * (1 + Real.log (z : ℝ))) ^ (3 * (k + 1)) := by
        gcongr
    _ = (2 : ℝ) ^ (3 * (k + 1)) * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) := by
        rw [mul_pow]; ring

end PollackDev9

namespace PollackDev10

private noncomputable def epsK (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))
private noncomputable def Bsplit (k z : ℕ) : ℕ := Nat.floor ((z : ℝ) ^ (epsK k))

private lemma one_sub_inv_le_exp_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hx : 0 < 1 - x := by linarith
  have hy : 0 < (1 - x)⁻¹ := inv_pos.mpr hx
  have hlog : -Real.log (1 - x) ≤ 2 * x := by
    have h1' := Real.log_le_sub_one_of_pos hy
    have hinvlog : Real.log ((1 - x)⁻¹) = -Real.log (1 - x) := by rw [Real.log_inv]
    rw [hinvlog] at h1'
    have hfrac : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt hx]; ring
    have hfrac_le : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ hx]; nlinarith
    linarith
  have hexp : Real.exp (-Real.log (1 - x)) ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log hx] at hexp
  exact hexp

private lemma numeric_split (k : ℕ) :
    ∃ Z0 : ℝ, 2 ≤ Z0 ∧ ∀ z : ℕ, Z0 ≤ (z : ℝ) →
      let κ : ℝ := (k : ℝ) + 1
      let B := Bsplit k z
      let T := (Nat.primesLE z).filter (fun p => p ≤ B)
      2 ≤ B ∧
      (∀ p ∈ Nat.primesLE z \ T, κ / (p : ℝ) < 1 / 2) ∧
      (∑ p ∈ T, (κ / (p : ℝ)) * Real.log (p : ℝ) ≤ (1 / 2) * Real.log (z : ℝ)) ∧
      (∏ p ∈ Nat.primesLE z \ T, (1 - κ / (p : ℝ))⁻¹ ≤ Real.exp (32 * κ ^ 2)) ∧
      0 < Real.log (z : ℝ) := by
  let κ : ℝ := (k : ℝ) + 1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : 1 ≤ κ := by dsimp [κ]; have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  let C0 : ℝ := Real.log 4 + 4
  have hC0pos : 0 < C0 := by dsimp [C0]; positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4κpos : 0 < Real.log (4 * κ) := Real.log_pos (by nlinarith)
  let a1 : ℝ := 4 * κ * (Real.log (4 * κ) + 1)
  let a2 : ℝ := 8 * κ * Real.log 2
  let a3 : ℝ := 4 * κ * Real.log 4
  let a4 : ℝ := 4 * κ * C0
  let a5 : ℝ := C0 + 1
  have ha1pos : 0 < a1 := by dsimp [a1]; positivity
  have ha2pos : 0 < a2 := by dsimp [a2]; positivity
  have ha3pos : 0 < a3 := by dsimp [a3]; positivity
  have ha4pos : 0 < a4 := by dsimp [a4]; positivity
  have ha5pos : 0 < a5 := by dsimp [a5]; linarith
  let L : ℝ := a1 + a2 + a3 + a4 + a5 + 1
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hL_a1 : a1 ≤ L := by dsimp [L]; linarith
  have hL_a2 : a2 ≤ L := by dsimp [L]; linarith
  have hL_a3 : a3 ≤ L := by dsimp [L]; linarith
  have hL_a4 : a4 ≤ L := by dsimp [L]; linarith
  have hL_a5 : a5 ≤ L := by dsimp [L]; linarith
  refine ⟨max 2 (Real.exp L), le_max_left _ _, ?_⟩
  intro z hz
  have hz2 : (2 : ℝ) ≤ z := le_trans (le_max_left _ _) hz
  have hz2n : 2 ≤ z := by exact_mod_cast hz2
  have hzpos : 0 < (z : ℝ) := by linarith
  have hzL : L ≤ Real.log (z : ℝ) := by
    have hexp : Real.exp L ≤ (z : ℝ) := le_trans (le_max_right _ _) hz
    have h := Real.log_le_log (Real.exp_pos L) hexp
    rwa [Real.log_exp] at h
  have hzlogpos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hLpos hzL
  have hC0le : C0 ≤ Real.log (z : ℝ) := by
    have : C0 ≤ a5 := by dsimp [a5]; linarith
    linarith
  have ha1le : a1 ≤ Real.log (z : ℝ) := le_trans hL_a1 hzL
  have ha2le : a2 ≤ Real.log (z : ℝ) := le_trans hL_a2 hzL
  have ha3le : a3 ≤ Real.log (z : ℝ) := le_trans hL_a3 hzL
  have ha4le : a4 ≤ Real.log (z : ℝ) := le_trans hL_a4 hzL
  let ε : ℝ := epsK k
  have hε : ε = 1 / (4 * κ) := rfl
  have hεpos : 0 < ε := by rw [hε]; positivity
  let x : ℝ := (z : ℝ) ^ ε
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxlog : Real.log x = ε * Real.log (z : ℝ) := by
    dsimp [x]; rw [Real.log_rpow hzpos]
  have hx4 : 4 ≤ x := by
    have hlog : Real.log 4 ≤ Real.log x := by
      rw [hxlog]
      have hmul : ε * a3 ≤ ε * Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_left ha3le (le_of_lt hεpos)
      have heq : ε * a3 = Real.log 4 := by rw [hε]; dsimp [a3]; field_simp [ne_of_gt hκ]
      linarith
    exact (Real.log_le_log_iff (by norm_num : 0 < (4 : ℝ)) hxpos).mp hlog
  have hx_le4κ : 4 * κ ≤ x := by
    have hlog : Real.log (4 * κ) ≤ Real.log x := by
      rw [hxlog]
      have hmul : ε * a1 ≤ ε * Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_left ha1le (le_of_lt hεpos)
      have heq : ε * a1 = Real.log (4 * κ) + 1 := by rw [hε]; dsimp [a1]; field_simp [ne_of_gt hκ]
      linarith
    exact (Real.log_le_log_iff (by positivity : 0 < 4 * κ) hxpos).mp hlog
  let B : ℕ := Bsplit k z
  have hBdef : B = Nat.floor x := rfl
  have hBle : (B : ℝ) ≤ x := by
    rw [hBdef]; dsimp [x]; exact Nat.floor_le (by positivity)
  have hBge_half : x / 2 ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    have hBgt : x - 1 < (B : ℝ) := by rw [hBdef]; linarith
    linarith
  have hB2 : 2 ≤ B := by
    have : (2 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  have hBpos : 0 < B := by omega
  have hBlogpos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlogB_le : Real.log (B : ℝ) ≤ ε * Real.log (z : ℝ) := by
    have h1 : Real.log (B : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hBle
    rwa [hxlog] at h1
  have hlogB_ge : (ε / 2) * Real.log (z : ℝ) ≤ Real.log (B : ℝ) := by
    have hBhalf_pos : 0 < x / 2 := by positivity
    have h1 : Real.log (x / 2) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hBhalf_pos hBge_half
    have hx2 : Real.log (x / 2) = Real.log x - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hxpos) (by norm_num)]
    rw [hx2, hxlog] at h1
    have hlogz2 : 2 / ε * Real.log 2 ≤ Real.log (z : ℝ) := by
      have heq : 2 / ε = 8 * κ := by rw [hε]; field_simp [ne_of_gt hκ]; ring
      rw [heq]
      dsimp [a2] at ha2le
      exact ha2le
    have hεlog2 : Real.log 2 ≤ (ε / 2) * Real.log (z : ℝ) := by
      have h2 : Real.log 2 = (ε / 2) * (2 / ε * Real.log 2) := by
        field_simp [ne_of_gt hεpos]
      rw [h2]
      exact mul_le_mul_of_nonneg_left hlogz2 (by positivity)
    linarith
  have hB_gt_2κ : 2 * κ ≤ (B : ℝ) := by linarith
  dsimp only
  refine ⟨hB2, ?_, ?_, ?_, hzlogpos⟩
  · intro p hp
    have hpS : p ∈ Nat.primesLE z := (Finset.mem_sdiff.mp hp).1
    have hpnotT : p ∉ (Nat.primesLE z).filter (fun q => q ≤ B) := (Finset.mem_sdiff.mp hp).2
    have hpB : B < p := by
      by_contra hnot
      apply hpnotT
      rw [Finset.mem_filter]
      exact ⟨hpS, by omega⟩
    have hpprime := (Nat.mem_primesLE.mp hpS).2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hpgt : 2 * κ < (p : ℝ) := lt_of_le_of_lt hB_gt_2κ (by exact_mod_cast hpB)
    rw [div_lt_iff₀ hppos]
    linarith
  · let T := (Nat.primesLE z).filter (fun p => p ≤ B)
    have hsub : T ⊆ Nat.primesLE B := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.2, (Nat.mem_primesLE.mp hp.1).2⟩
    have h1 : ∑ p ∈ T, (κ / (p : ℝ)) * Real.log (p : ℝ) =
        κ * ∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p hp; ring
    rw [h1]
    have hsumle : ∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE B, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hprime := (Nat.mem_primesLE.mp hp).2
      have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (le_of_lt hppos)
    have hsumle2 := hsumle.trans (PollackDev7.sum_log_div_nat_primesLE (N := B) (by omega))
    have hεlog : ε * Real.log (z : ℝ) = Real.log (z : ℝ) / (4 * κ) := by
      rw [hε]; ring
    have hstep : Real.log (B : ℝ) ≤ Real.log (z : ℝ) / (4 * κ) := by
      simpa [hεlog] using hlogB_le
    have hdiv : Real.log (z : ℝ) / (4 * κ) + C0 ≤ Real.log (z : ℝ) := by
      have h4 : 4 * κ * C0 ≤ Real.log (z : ℝ) := by
        dsimp [a4] at ha4le; exact ha4le
      have h4κ : 0 < 4 * κ := by positivity
      have hC0div : C0 ≤ Real.log (z : ℝ) / (4 * κ) := by
        rw [le_div_iff₀ h4κ]
        linarith
      have hle1 : Real.log (z : ℝ) / (4 * κ) + C0 ≤ Real.log (z : ℝ) / (2 * κ) := by
        have heq : Real.log (z : ℝ) / (2 * κ) = 2 * (Real.log (z : ℝ) / (4 * κ)) := by
          field_simp [ne_of_gt hκ]; ring
        rw [heq]; linarith
      have hle2 : Real.log (z : ℝ) / (2 * κ) ≤ Real.log (z : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hzlogpos, hκ1]
      linarith
    have hκBle : κ * Real.log (B : ℝ) ≤ (1 / 4) * Real.log (z : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hstep (le_of_lt hκ)
      have hε4 : κ * (Real.log (z : ℝ) / (4 * κ)) = (1 / 4) * Real.log (z : ℝ) := by
        field_simp [ne_of_gt hκ]
      linarith
    have hκCle : κ * C0 ≤ (1 / 4) * Real.log (z : ℝ) := by
      have h4 : 4 * κ * C0 ≤ Real.log (z : ℝ) := by
        dsimp [a4] at ha4le; exact ha4le
      linarith
    have hκB : κ * ∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ) ≤
        κ * (Real.log (B : ℝ) + C0) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hκ)
      linarith
    have hκsumC : κ * (Real.log (B : ℝ) + C0) ≤ (1 / 2) * Real.log (z : ℝ) := by
      nlinarith
    exact hκB.trans hκsumC
  · let T := (Nat.primesLE z).filter (fun p => p ≤ B)
    have hmem_gt : ∀ p ∈ Nat.primesLE z \ T, 2 * κ < (p : ℝ) := by
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpnotT := (Finset.mem_sdiff.mp hp).2
      have hpprime := (Nat.mem_primesLE.mp hpS).2
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hpB : B < p := by
        by_contra hnot
        apply hpnotT; rw [Finset.mem_filter]; exact ⟨hpS, by omega⟩
      exact lt_of_le_of_lt hB_gt_2κ (by exact_mod_cast hpB)
    have hterm : ∀ p ∈ Nat.primesLE z \ T,
        (1 - κ / (p : ℝ))⁻¹ ≤ Real.exp (2 * κ / (p : ℝ)) := by
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpprime := (Nat.mem_primesLE.mp hpS).2
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hpgt := hmem_gt p hp
      have h1 : κ / (p : ℝ) < 1 / 2 := by rw [div_lt_iff₀ hppos]; linarith
      have h0 : 0 ≤ κ / (p : ℝ) := by positivity
      have := one_sub_inv_le_exp_two h0 (le_of_lt h1)
      simpa [mul_div_assoc] using this
    have hprodle : ∏ p ∈ Nat.primesLE z \ T, (1 - κ / (p : ℝ))⁻¹ ≤
        ∏ p ∈ Nat.primesLE z \ T, Real.exp (2 * κ / (p : ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpS := (Finset.mem_sdiff.mp hp).1
        have hpprime := (Nat.mem_primesLE.mp hpS).2
        have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
        have hpgt := hmem_gt p hp
        have h1 : κ / (p : ℝ) < 1 / 2 := by rw [div_lt_iff₀ hppos]; linarith
        have hpos : 0 < 1 - κ / (p : ℝ) := by linarith
        positivity
      · intro p hp; exact hterm p hp
    have hprod_exp : ∏ p ∈ Nat.primesLE z \ T, Real.exp (2 * κ / (p : ℝ)) =
        Real.exp (∑ p ∈ Nat.primesLE z \ T, 2 * κ / (p : ℝ)) := by
      rw [← Real.exp_sum]
    rw [hprod_exp] at hprodle
    apply hprodle.trans
    apply Real.exp_le_exp.mpr
    have hsum_rec : ∑ p ∈ Nat.primesLE z \ T, 2 * κ / (p : ℝ) =
        2 * κ * ∑ p ∈ Nat.primesLE z \ T, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p hp; ring
    rw [hsum_rec]
    have hrec_le : ∑ p ∈ Nat.primesLE z \ T, (1 : ℝ) / (p : ℝ) ≤
        (Real.log (z : ℝ) + C0) / Real.log (B : ℝ) := by
      have hterm2 : ∀ p ∈ Nat.primesLE z \ T,
          (1 : ℝ) / (p : ℝ) ≤ (Real.log (p : ℝ) / (p : ℝ)) / Real.log (B : ℝ) := by
        intro p hp
        have hpS := (Finset.mem_sdiff.mp hp).1
        have hpnotT := (Finset.mem_sdiff.mp hp).2
        have hpprime := (Nat.mem_primesLE.mp hpS).2
        have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
        have hpBn : B < p := by
          by_contra hnot
          apply hpnotT; rw [Finset.mem_filter]; exact ⟨hpS, by omega⟩
        have hpB : (B : ℝ) < (p : ℝ) := by exact_mod_cast hpBn
        have hlogp_ge : Real.log (B : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by positivity) (le_of_lt hpB)
        have hppos' : (0 : ℝ) < (p : ℝ) := hppos
        have hlogBpos' : 0 < Real.log (B : ℝ) := hBlogpos
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogBpos' hlogp_ge
        calc (1 : ℝ) / (p : ℝ) = (1 / (p : ℝ)) * 1 := by ring
          _ ≤ (1 / (p : ℝ)) * (Real.log (p : ℝ) / Real.log (B : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ hlogBpos']; simpa using hlogp_ge
          _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log (B : ℝ) := by ring
      have hsum_le := Finset.sum_le_sum hterm2
      have hsum_le2 : ∑ p ∈ Nat.primesLE z \ T, Real.log (p : ℝ) / (p : ℝ) ≤
          ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
        intro p hp _
        have hprime := (Nat.mem_primesLE.mp hp).2
        have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (le_of_lt hppos)
      have hsum_le3 := hsum_le2.trans (PollackDev7.sum_log_div_nat_primesLE (N := z) (by omega))
      have hsum_le4 : ∑ p ∈ Nat.primesLE z \ T, (Real.log (p : ℝ) / (p : ℝ)) / Real.log (B : ℝ)
          ≤ (Real.log (z : ℝ) + C0) / Real.log (B : ℝ) := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (le_of_lt hBlogpos)
        linarith
      exact hsum_le.trans hsum_le4
    have hfactor : 2 * κ * ((Real.log (z : ℝ) + C0) / Real.log (B : ℝ)) ≤ 32 * κ ^ 2 := by
      have hlogB_ge2 : (1 / (8 * κ)) * Real.log (z : ℝ) ≤ Real.log (B : ℝ) := by
        have h_eq : (ε / 2) = 1 / (8 * κ) := by rw [hε]; field_simp [ne_of_gt hκ]; ring
        simpa [h_eq] using hlogB_ge
      have hnum : Real.log (z : ℝ) + C0 ≤ 2 * Real.log (z : ℝ) := by linarith
      have hdenpos : 0 < Real.log (B : ℝ) := hBlogpos
      have hratio : (Real.log (z : ℝ) + C0) / Real.log (B : ℝ) ≤ 16 * κ := by
        have hpos8 : 0 < 8 * κ := by positivity
        rw [div_le_iff₀ hdenpos]
        have hstep : (1 / (8 * κ)) * Real.log (z : ℝ) ≤ Real.log (B : ℝ) := hlogB_ge2
        have := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 16 * κ)
        have heq : (16 * κ) * ((1 / (8 * κ)) * Real.log (z : ℝ)) = 2 * Real.log (z : ℝ) := by
          field_simp [ne_of_gt hκ]; ring
        linarith
      have := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * κ)
      have heq : 2 * κ * (16 * κ) = 32 * κ ^ 2 := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hrec_le (by positivity : 0 ≤ 2 * κ)).trans hfactor

end PollackDev10

namespace PollackDev11

private lemma selbergBoundingSum_ge
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Ω' : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω' p).card) (hlt : ∀ p ∈ S, (Ω' p).card < p)
    (A B z k : ℕ) (hz : 2 ≤ z)
    (T : Finset ℕ) (hTS : T ⊆ S)
    (M : ℝ) (hM : 0 < M)
    (hmarkov : ∑ p ∈ T, (((Ω' p).card : ℝ) / (p : ℝ)) * Real.log (p : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (z : ℝ))
    (hlarge : ∏ p ∈ S \ T, (1 - (((Ω' p).card : ℝ) / (p : ℝ)))⁻¹ ≤ M) :
    let hD : 1 ≤ (z : ℝ) ^ 2 := by
      have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
    let s := JointResidue1145.residueSieve S hS Ω' hpos hlt A B ((z : ℝ) ^ 2) hD
    (1 / (2 * M)) * ∏ p ∈ S, (1 - (((Ω' p).card : ℝ) / (p : ℝ)))⁻¹ ≤ s.selbergBoundingSum := by
  intro hD s
  let a : ℕ → ℝ := fun p => ((Ω' p).card : ℝ) / (p : ℝ)
  have ha0 : ∀ p ∈ S, 0 ≤ a p := by
    intro p hp
    have hpprime := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    dsimp [a]
    exact div_nonneg (by positivity) (le_of_lt hppos)
  have ha1 : ∀ p ∈ S, a p < 1 := by
    intro p hp
    have hpprime := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    rw [show a p = ((Ω' p).card : ℝ) / (p : ℝ) from rfl]
    rw [div_lt_one hppos]
    exact_mod_cast hlt p hp
  have hlb := PollackDev6.lower_bound_of_split S T hTS hS a ha0 ha1 z (by omega) M hM
    (by simpa [a] using hmarkov) (by simpa [a] using hlarge)
  have heq := PollackDev6.selbergBoundingSum_eq S hS Ω' hpos hlt A B z hz
  have heq' : s.selbergBoundingSum =
      ∑ U ∈ S.powerset,
        (if ((∏ p ∈ U, p : ℕ) ≤ z) then PollackBrun2.wgt a U else 0) := by
    simpa [a, s, hD] using heq
  rw [heq']
  exact hlb

end PollackDev11

namespace PollackBrun2

private lemma prod_r_le_mertens_mul_prod_nu
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (r ν : ℕ → ℕ)
    (hνp : ∀ p ∈ S, ν p < p)
    (hrp : ∀ p ∈ S, r p < p)
    (hcard : ∀ p ∈ S, ν p + 1 ≤ r p) :
    ∏ p ∈ S, (1 - (r p : ℝ) / (p : ℝ)) ≤
      (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) := by
  have hnonnegL : ∀ p ∈ S, 0 ≤ 1 - (r p : ℝ) / (p : ℝ) := by
    intro p hp
    have hpprime := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hlt : (r p : ℝ) < p := by exact_mod_cast hrp p hp
    have : (r p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hppos).mpr (le_of_lt hlt)
    linarith
  have hterm : ∀ p ∈ S,
      (1 - (r p : ℝ) / (p : ℝ)) ≤
        (1 - (1 : ℝ) / (p : ℝ)) * (1 - (ν p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpprime := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hrge : (ν p : ℝ) + 1 ≤ (r p : ℝ) := by exact_mod_cast hcard p hp
    have h1 : 1 - (r p : ℝ) / (p : ℝ) ≤ 1 - ((ν p : ℝ) + 1) / (p : ℝ) := by
      have hdiv : ((ν p : ℝ) + 1) / (p : ℝ) ≤ (r p : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right hrge (le_of_lt hppos)
      linarith
    have h2 : 1 - ((ν p : ℝ) + 1) / (p : ℝ) ≤
        (1 - (1 : ℝ) / (p : ℝ)) * (1 - (ν p : ℝ) / (p : ℝ)) := by
      have hdiff : (1 - (1 : ℝ) / (p : ℝ)) * (1 - (ν p : ℝ) / (p : ℝ)) -
          (1 - ((ν p : ℝ) + 1) / (p : ℝ)) = (ν p : ℝ) / (p : ℝ) ^ 2 := by
        field_simp [ne_of_gt hppos]; ring
      have hnonneg : 0 ≤ (ν p : ℝ) / (p : ℝ) ^ 2 := by positivity
      linarith
    linarith
  have hprod := Finset.prod_le_prod hnonnegL hterm
  calc ∏ p ∈ S, (1 - (r p : ℝ) / (p : ℝ))
      ≤ ∏ p ∈ S, ((1 - (1 : ℝ) / (p : ℝ)) * (1 - (ν p : ℝ) / (p : ℝ))) := hprod
    _ = (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) *
          (∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) := by rw [Finset.prod_mul_distrib]

end PollackBrun2

namespace PollackBrun2

open PollackBrun4 PollackDev10 PollackDev11 PollackDev9 PollackBrun PollackDev7


end PollackBrun2



open PollackBrun2 PollackBrun4 PollackDev7 PollackDev9 PollackDev10 PollackDev11 PollackBrun
open HughesCSP Finset
open scoped BigOperators ArithmeticFunction.omega Real

theorem _root_.P2MRelease.sol_HughesCSP_Paper_pollack_brun_upper_corrected : ∀ (k : ℕ), ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧
    ∀ (z : ℕ), Z0 ≤ (z : ℝ) → ∀ (A B : ℕ) (ν : ℕ → ℕ) (Ω : ℕ → Finset ℕ),
      (∀ p ∈ Nat.primesLE z,
        0 ∈ Ω p ∧ Ω p ⊆ Finset.range p ∧ ν p < p ∧ ν p ≤ k ∧
          ν p + 1 ≤ (Ω p).card ∧ (Ω p).card ≤ k + 1) →
      (((Finset.Ioc A B).filter
          (fun n : ℕ => ∀ p ∈ Nat.primesLE z, n % p ∉ Ω p)).card : ℝ) ≤
        C * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
              ∏ p ∈ Nat.primesLE z, (1 - (ν p : ℝ) / (p : ℝ))) +
          C * (z : ℝ) ^ 2 *
              (1 + Real.log (z : ℝ)) ^ (3 * (k + 1)) := by
  intro k
  obtain ⟨Cm, Zm, hCmpos, hZm2, hmert⟩ :=PollackDev7.mertens_product_upper
  obtain ⟨Znum, hZnum2, hnum⟩ := PollackDev10.numeric_split k
  let κ : ℝ := (k : ℝ) + 1
  let M : ℝ := Real.exp (32 * κ ^ 2)
  have hMpos : 0 < M := by dsimp [M]; positivity
  let Cerr : ℝ := (2 : ℝ) ^ (3 * (k + 1))
  have hCerrpos : 0 < Cerr := by dsimp [Cerr]; positivity
  let C : ℝ := max (max (2 * M * Cm) Cerr) 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, max (max Znum Zm) 2, hCpos, le_max_right _ _, ?_⟩
  intro z hz A B ν Ω hΩ
  have hz2 : (2 : ℝ) ≤ z := le_trans (le_max_right _ _) hz
  have hz2n : 2 ≤ z := by exact_mod_cast hz2
  have hZnum : Znum ≤ (z : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hZm : Zm ≤ (z : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  let S : Finset ℕ := Nat.primesLE z
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hΩsub : ∀ p ∈ S, Ω p ⊆ Finset.range p := fun p hp => (hΩ p hp).2.1
  have hνp : ∀ p ∈ S, ν p < p := fun p hp => (hΩ p hp).2.2.1
  have hcardge : ∀ p ∈ S, ν p + 1 ≤ (Ω p).card := fun p hp => (hΩ p hp).2.2.2.2.1
  have hcardle : ∀ p ∈ S, (Ω p).card ≤ k + 1 := fun p hp => (hΩ p hp).2.2.2.2.2
  let Ω' : (p : ℕ) → Finset (ZMod p) := fun p => PollackBrun4.zmodSet p (Ω p)
  have hcard_zmod : ∀ p ∈ S, (Ω' p).card = (Ω p).card := by
    intro p hp
    exact PollackBrun4.card_zmodSet_of_subset_range (hΩsub p hp)
  have hnumz := hnum z hZnum
  dsimp only at hnumz
  obtain ⟨hB2, hlarge_num, hmarkov_num, hlargeprod, hlogzpos⟩ := hnumz
  let Bsplitv : ℕ := PollackDev10.Bsplit k z
  let T : Finset ℕ := S.filter (fun p => p ≤ Bsplitv)
  have hT_eq : T = (Nat.primesLE z).filter (fun p => p ≤ PollackDev10.Bsplit k z) := rfl
  -- trivial case
  by_cases htriv : ∃ p ∈ S, (Ω p).card = p
  · obtain ⟨p0, hp0S, hp0card⟩ := htriv
    have hrange : Ω p0 = Finset.range p0 := by
      apply Finset.eq_of_subset_of_card_le (hΩsub p0 hp0S)
      rw [hp0card, Finset.card_range]
    have hempty : (Finset.Ioc A B).filter
        (fun n : ℕ => ∀ p ∈ S, n % p ∉ Ω p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn h
      have hmem : n % p0 ∈ Ω p0 := by
        rw [hrange]
        exact Finset.mem_range.mpr (Nat.mod_lt n (hSprime p0 hp0S).pos)
      exact h p0 hp0S hmem
    have hprodν_nonneg : 0 ≤ ∏ p ∈ S, (1 - ((ν p : ℝ) / (p : ℝ))) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpprime := hSprime p hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hνlt : (ν p : ℝ) < p := by exact_mod_cast hνp p hp
      have hge : 1 - (ν p : ℝ) / (p : ℝ) ≥ 0 := by
        have : (ν p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hppos).mpr (le_of_lt hνlt)
        linarith
      exact hge
    have hmain_nonneg : 0 ≤ ((B - A : ℕ) : ℝ) / Real.log (z : ℝ) *
        ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)) := by
      have hBA : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) := by positivity
      have hlogpos : 0 < Real.log (z : ℝ) := by simpa [S] using hlogzpos
      have := div_nonneg hBA (le_of_lt hlogpos)
      exact mul_nonneg this hprodν_nonneg
    have herr_nonneg : 0 ≤ (z : ℝ) ^ 2 *
        (1 + Real.log (z : ℝ)) ^ (3 * (k + 1)) := by
      have hlogpos : 0 < Real.log (z : ℝ) := by simpa [S] using hlogzpos
      positivity
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    have hterm_nonneg : 0 ≤ C * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
        ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) +
          C * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) := by
      have h1 := mul_nonneg (le_of_lt hCpos) hmain_nonneg
      have h2 := mul_nonneg (le_of_lt hCpos) herr_nonneg
      have : C * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) =
          C * (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1)) := by ring
      linarith
    simpa [S, mul_assoc] using hterm_nonneg
  · -- nontrivial: all card < p
    have hlt_nat : ∀ p ∈ S, (Ω p).card < p := by
      intro p hp
      have hle : (Ω p).card ≤ p := by
        have := Finset.card_le_card (hΩsub p hp)
        simpa [Finset.card_range] using this
      have hne : (Ω p).card ≠ p := fun h => htriv ⟨p, hp, h⟩
      omega
    have hlt_zmod : ∀ p ∈ S, (Ω' p).card < p := by
      intro p hp; rw [hcard_zmod p hp]; exact hlt_nat p hp
    have hpos_zmod : ∀ p ∈ S, 0 < (Ω' p).card := by
      intro p hp
      rw [hcard_zmod p hp]
      have := hcardge p hp
      omega
    have hcardle_zmod : ∀ p ∈ S, (Ω' p).card ≤ k + 1 := by
      intro p hp; rw [hcard_zmod p hp]; exact hcardle p hp
    have hD : 1 ≤ (z : ℝ) ^ 2 := by
      have hzR : (2 : ℝ) ≤ z := hz2
      nlinarith
    let s := JointResidue1145.residueSieve S hSprime Ω' hpos_zmod hlt_zmod
      A B ((z : ℝ) ^ 2) hD
    have hsifted_eq := JointResidue1145.siftedSum_eq S hSprime Ω' hpos_zmod hlt_zmod
      A B ((z : ℝ) ^ 2) hD
    have hfilt : (Finset.Ioc A B).filter
          (fun n : ℕ => ∀ p ∈ S, ((n : ℕ) : ZMod p) ∉ Ω' p) =
        (Finset.Ioc A B).filter (fun n : ℕ => ∀ p ∈ S, n % p ∉ Ω p) := by
      apply Finset.filter_congr
      intro n hn
      constructor
      · intro h p hp
        have hiff := PollackBrun4.mem_zmodSet_iff (hΩsub p hp) (p := p) (n := n)
        exact fun hmem => h p hp (hiff.mpr hmem)
      · intro h p hp
        have hiff := PollackBrun4.mem_zmodSet_iff (hΩsub p hp) (p := p) (n := n)
        exact fun hmem => h p hp (hiff.mp hmem)
    have hLHS_eq : (((Finset.Ioc A B).filter
          (fun n : ℕ => ∀ p ∈ S, n % p ∉ Ω p)).card : ℝ) = s.siftedSum := by
      rw [hsifted_eq, hfilt]
    have hfund := PollackBrun.pack_fundamental s
    have htX : s.totalMass = ((B - A : ℕ) : ℝ) := rfl
    have herr_bound := PollackDev9.remainder_le S hSprime Ω' hpos_zmod hlt_zmod A B z hz2n k hcardle_zmod
    -- lower bound
    let a : ℕ → ℝ := fun p => ((Ω' p).card : ℝ) / (p : ℝ)
    have ha_eq : ∀ p ∈ S, a p = ((Ω p).card : ℝ) / (p : ℝ) := by
      intro p hp; dsimp [a]; rw [hcard_zmod p hp]
    have ha0 : ∀ p ∈ S, 0 ≤ a p := by
      intro p hp
      have hpprime := hSprime p hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      dsimp [a]
      exact div_nonneg (by positivity) (le_of_lt hppos)
    have ha1 : ∀ p ∈ S, a p < 1 := by
      intro p hp
      have hpprime := hSprime p hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      dsimp [a]
      rw [div_lt_one hppos]
      exact_mod_cast hlt_zmod p hp
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have hκpos : 0 < κ := by dsimp [κ]; positivity
    have ha_le_κ : ∀ p ∈ S, a p ≤ κ / (p : ℝ) := by
      intro p hp
      have hpprime := hSprime p hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hle : ((Ω p).card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hcardle p hp
      dsimp [a, κ]
      rw [hcard_zmod p hp]
      exact div_le_div_of_nonneg_right hle (le_of_lt hppos)
    have hmarkov_a : ∑ p ∈ T, a p * Real.log (p : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (z : ℝ) := by
      have hsum_le : ∑ p ∈ T, a p * Real.log (p : ℝ) ≤
          ∑ p ∈ T, (κ / (p : ℝ)) * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpS : p ∈ S := Finset.filter_subset _ _ hp
        have hpprime := hSprime p hpS
        have hlogp : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hpprime.one_le)
        exact mul_le_mul_of_nonneg_right (ha_le_κ p hpS) hlogp
      have hmarkov_num' : ∑ p ∈ T, (κ / (p : ℝ)) * Real.log (p : ℝ) ≤
          (1 / 2 : ℝ) * Real.log (z : ℝ) := by
        simpa [T, Bsplitv, S, κ] using hmarkov_num
      exact hsum_le.trans hmarkov_num'
    have hlarge_a : ∏ p ∈ S \ T, (1 - a p)⁻¹ ≤ M := by
      have hmem_S : ∀ p ∈ S \ T, p ∈ Nat.primesLE z \ (Nat.primesLE z).filter (fun q => q ≤ PollackDev10.Bsplit k z) := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
        have hpnotT : p ∉ T := (Finset.mem_sdiff.mp hp).2
        refine Finset.mem_sdiff.mpr ⟨by simpa [S] using hpS, ?_⟩
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact hpnotT (Finset.mem_filter.mpr ⟨hpS, by simpa [Bsplitv] using hmem.2⟩)
      have hnum_lt : ∀ p ∈ S \ T, κ / (p : ℝ) < 1 / 2 := by
        intro p hp
        have := hlarge_num p (hmem_S p hp)
        simpa [κ] using this
      have hterm : ∀ p ∈ S \ T, (1 - a p)⁻¹ ≤ (1 - κ / (p : ℝ))⁻¹ := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
        have hpprime := hSprime p hpS
        have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
        have ha_le : a p ≤ κ / (p : ℝ) := ha_le_κ p hpS
        have hlt : κ / (p : ℝ) < 1 / 2 := hnum_lt p hp
        have hpos1 : 0 < 1 - κ / (p : ℝ) := by linarith
        have hle : 1 - κ / (p : ℝ) ≤ 1 - a p := by linarith
        simpa [one_div] using one_div_le_one_div_of_le hpos1 hle
      have hprod_le : ∏ p ∈ S \ T, (1 - a p)⁻¹ ≤
          ∏ p ∈ S \ T, (1 - κ / (p : ℝ))⁻¹ := by
        apply Finset.prod_le_prod
        · intro p hp
          have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
          have hpprime := hSprime p hpS
          have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
          have ha_le : a p ≤ κ / (p : ℝ) := ha_le_κ p hpS
          have hlt : κ / (p : ℝ) < 1 / 2 := hnum_lt p hp
          have hpos2 : 0 < 1 - a p := by linarith
          exact le_of_lt (inv_pos.mpr hpos2)
        · intro p hp; exact hterm p hp
      have hprod_num' : ∏ p ∈ S \ T, (1 - κ / (p : ℝ))⁻¹ ≤ Real.exp (32 * κ ^ 2) := by
        have hT_eq2 : S \ T = Nat.primesLE z \ (Nat.primesLE z).filter (fun p => p ≤ PollackDev10.Bsplit k z) := by
          ext p; simp [S, T, Bsplitv]
        rw [hT_eq2]
        simpa [κ] using hlargeprod
      exact hprod_le.trans hprod_num'
    have hSge := PollackDev11.selbergBoundingSum_ge S hSprime Ω' hpos_zmod hlt_zmod
      A B z k hz2n T hTS M hMpos hmarkov_a hlarge_a
    have hSge' : (1 / (2 * M)) * ∏ p ∈ S, (1 - a p)⁻¹ ≤ s.selbergBoundingSum := by
      simpa [a, s, hD, M] using hSge
    have hprod_inv_pos : 0 < ∏ p ∈ S, (1 - a p)⁻¹ := by
      apply Finset.prod_pos
      intro p hp
      have h1 := ha1 p hp
      have hpos : 0 < 1 - a p := by linarith
      positivity
    have hSpos : 0 < s.selbergBoundingSum := by
      have hT : 0 < (1 / (2 * M)) * ∏ p ∈ S, (1 - a p)⁻¹ := by positivity
      exact lt_of_lt_of_le hT hSge'
    have hprod_inv_le : ∏ p ∈ S, (1 - a p)⁻¹ ≤ 2 * M * s.selbergBoundingSum := by
      have hmul := mul_le_mul_of_nonneg_left hSge' (by positivity : 0 ≤ 2 * M)
      have heq : 2 * M * ((1 / (2 * M)) * ∏ p ∈ S, (1 - a p)⁻¹) =
          ∏ p ∈ S, (1 - a p)⁻¹ := by field_simp [ne_of_gt hMpos]
      linarith
    have hSinv_le : s.selbergBoundingSum⁻¹ ≤ 2 * M * ∏ p ∈ S, (1 - a p) := by
      have hinv := one_div_le_one_div_of_le hprod_inv_pos hprod_inv_le
      simp only [one_div] at hinv
      have h2MSpos : 0 < 2 * M * s.selbergBoundingSum := by positivity
      have hleft : (2 * M * s.selbergBoundingSum)⁻¹ =
          (2 * M)⁻¹ * s.selbergBoundingSum⁻¹ := by rw [mul_inv]
      have hright : (∏ p ∈ S, (1 - a p)⁻¹)⁻¹ = ∏ p ∈ S, (1 - a p) := by
        rw [Finset.prod_inv_distrib]
        simp
      rw [hleft, hright] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * M)
      have heq : 2 * M * ((2 * M)⁻¹ * s.selbergBoundingSum⁻¹) =
          s.selbergBoundingSum⁻¹ := by field_simp [ne_of_gt hMpos]
      linarith
    have hmain_step1 : s.totalMass / s.selbergBoundingSum ≤
        (2 * M) * (((B - A : ℕ) : ℝ) * ∏ p ∈ S, (1 - a p)) := by
      rw [div_eq_mul_inv]
      have hXnonneg : 0 ≤ s.totalMass := by rw [htX]; positivity
      have hmul := mul_le_mul_of_nonneg_left hSinv_le hXnonneg
      calc s.totalMass * s.selbergBoundingSum⁻¹
          ≤ s.totalMass * (2 * M * ∏ p ∈ S, (1 - a p)) := hmul
        _ = (2 * M) * (s.totalMass * ∏ p ∈ S, (1 - a p)) := by ring
        _ = (2 * M) * (((B - A : ℕ) : ℝ) * ∏ p ∈ S, (1 - a p)) := by rw [htX]
    have ha_prod_eq : ∏ p ∈ S, (1 - a p) =
        ∏ p ∈ S, (1 - ((Ω p).card : ℝ) / (p : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [ha_eq p hp]
    have hconv := PollackBrun2.prod_r_le_mertens_mul_prod_nu S hSprime
      (fun p => (Ω p).card) ν hνp hlt_nat hcardge
    have hprodν_nonneg : 0 ≤ ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpprime := hSprime p hp
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hνlt : (ν p : ℝ) < p := by exact_mod_cast hνp p hp
      have : (ν p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hppos).mpr (le_of_lt hνlt)
      linarith
    have hmert_z : ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) ≤ Cm / Real.log (z : ℝ) := by
      simpa [S] using hmert z hZm
    have hprod_le : ∏ p ∈ S, (1 - ((Ω p).card : ℝ) / (p : ℝ)) ≤
        (Cm / Real.log (z : ℝ)) * ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hmert_z hprodν_nonneg
      exact hconv.trans hmul
    have hmain_step2 : s.totalMass / s.selbergBoundingSum ≤
        (2 * M * Cm) * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
          ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) := by
      have hXnonneg : 0 ≤ ((B - A : ℕ) : ℝ) := by positivity
      have hfactor_nonneg : 0 ≤ (2 * M) * ((B - A : ℕ) : ℝ) := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hprod_le hfactor_nonneg
      -- from hmain_step1 and ha_prod_eq
      have hXprod : ((B - A : ℕ) : ℝ) * ∏ p ∈ S, (1 - a p) =
          ((B - A : ℕ) : ℝ) * ∏ p ∈ S, (1 - ((Ω p).card : ℝ) / (p : ℝ)) := by
        rw [ha_prod_eq]
      have hstep := hmain_step1
      rw [ha_prod_eq] at hstep
      -- hstep: ... ≤ 2M*(X*prod)
      have hmul3 : (2 * M) * (((B - A : ℕ) : ℝ) * ∏ p ∈ S, (1 - ((Ω p).card : ℝ) / (p : ℝ))) ≤
          (2 * M) * (((B - A : ℕ) : ℝ) * ((Cm / Real.log (z : ℝ)) *
            ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * M)
        apply mul_le_mul_of_nonneg_left hprod_le hXnonneg
      have hfinal_alg : (2 * M) * (((B - A : ℕ) : ℝ) * ((Cm / Real.log (z : ℝ)) *
            ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)))) =
          (2 * M * Cm) * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
            ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) := by
        ring
      calc s.totalMass / s.selbergBoundingSum
          ≤ (2 * M) * (((B - A : ℕ) : ℝ) * ∏ p ∈ S, (1 - ((Ω p).card : ℝ) / (p : ℝ))) := hstep
        _ ≤ (2 * M) * (((B - A : ℕ) : ℝ) * ((Cm / Real.log (z : ℝ)) *
            ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)))) := hmul3
        _ = _ := hfinal_alg
    have hCmain_le : 2 * M * Cm ≤ C := by
      dsimp [C]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hCerr_le : Cerr ≤ C := by
      dsimp [C]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hmain_unit_nonneg : 0 ≤
        (((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
          ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ)) := by
      have hBA : 0 ≤ ((B - A : ℕ) : ℝ) := by positivity
      have hlogpos : 0 < Real.log (z : ℝ) := by simpa [S] using hlogzpos
      exact mul_nonneg (div_nonneg hBA (le_of_lt hlogpos)) hprodν_nonneg
    have herr_unit_nonneg : 0 ≤ (z : ℝ) ^ 2 *
        (1 + Real.log (z : ℝ)) ^ (3 * (k + 1)) := by
      have hlogpos : 0 < Real.log (z : ℝ) := by simpa [S] using hlogzpos
      positivity
    have herr_nonneg : 0 ≤ ∑ d ∈ s.prodPrimes.divisors,
        (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) := by
      apply Finset.sum_nonneg
      intro d hd
      by_cases hle : (d : ℝ) ≤ s.level
      · rw [if_pos hle]; positivity
      · rw [if_neg hle]
    have hLHS_le : s.siftedSum ≤
        (2 * M * Cm) * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
          ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) +
        Cerr * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) := by
      refine hfund.trans ?_
      have hfund_step : s.siftedSum ≤ s.totalMass / s.selbergBoundingSum +
          ∑ d ∈ s.prodPrimes.divisors,
            (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) := by
        simpa [htX] using hfund
      have herr_bound' : (∑ d ∈ s.prodPrimes.divisors,
          (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0)) ≤
          Cerr * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) := by
        simpa [Cerr, s, hD] using herr_bound
      linarith [hmain_step2, herr_bound', hfund_step]
    have hRHS_ge : (2 * M * Cm) * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
          ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) +
        Cerr * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) ≤
        C * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
          ∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))) +
          C * ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ (3 * (k + 1))) := by
      have h1 := mul_le_mul_of_nonneg_right hCmain_le hmain_unit_nonneg
      have h2 := mul_le_mul_of_nonneg_right hCerr_le herr_unit_nonneg
      linarith
    have hfinal := hLHS_le.trans hRHS_ge
    rw [← hLHS_eq] at hfinal
    simpa [S, mul_assoc] using hfinal
