/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.SS4SelbergSieve.selbergBoundingSum_ge`, Prove2Me theorem 79a4f894-2e94-50f0-a478-8505579dfd18
  https://prove2.me/theorems/79a4f894-2e94-50f0-a478-8505579dfd18
Submission fd7e4936-ac47-4df1-b880-20e30b2774ec by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selbergBoundingSum_ge`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
import Theorems.Thm_HughesCSP_SS4SelbergSieve_sum_mul_subst
import Theorems.Thm_HughesCSP_Sieve_conv_selbergTerms_eq_selbergTerms_mul_nu
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

-- from Compat0df444a.lean
namespace HughesCSP

universe u

private theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} :
    (ite c t e) = e := if_neg hnc

end HughesCSP

section

open HughesCSP

universe u

namespace Finset

variable {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
  {f g : ι → R} {s t : Finset ι}

end Finset

end

namespace HughesCSP

universe u

end HughesCSP

section

open HughesCSP

universe u

namespace Finset

variable {ι α N : Type*} [CommMonoid N] [PartialOrder N] [MulLeftMono N] {f : ι → N}
  {s : Finset ι}

end Finset

end

namespace HughesCSP

universe u

end HughesCSP

section

open HughesCSP

universe u

namespace Real

open MeasureTheory

open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end Real

end

namespace HughesCSP

universe u

end HughesCSP

section

open HughesCSP

universe u

namespace Matrix

namespace SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

end SpecialLinearGroup

section SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {R : Type*} [CommRing R]

end SpecialLinearGroup

section field

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

local notation "q" => Fintype.card 𝔽

variable (n : ℕ)

end field

end Matrix

end

namespace HughesCSP

universe u

end HughesCSP

-- from SS4Selberg.lean
namespace HughesCSP

noncomputable section

open scoped BigOperators Sieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat Sieve.UpperBoundSieve ArithmeticFunction Sieve

namespace SS4SelbergSieve

variable (s : SS4SelbergSieve)

local notation3 "ν" => Sieve.nu (toSieve s)

local notation3 "P" => Sieve.prodPrimes (toSieve s)

local notation3 "a" => Sieve.weights (toSieve s)

local notation3 "X" => Sieve.totalMass (toSieve s)

local notation3 "R" => Sieve.rem (toSieve s)

local notation3 "g" => Sieve.selbergTerms (toSieve s)

local notation3 "y" => SS4SelbergSieve.level s

local notation3 "hy" => SS4SelbergSieve.one_le_level s

local notation3 "S" => SS4SelbergSieve.selbergBoundingSum s

local notation3 "γ" => SS4SelbergSieve.selbergWeights s

local notation3 "μ⁺" => SS4SelbergSieve.selbergMuPlus s

private lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d)
    (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  rcases hkd with ⟨r, hr⟩
  have hrdvd : r ∣ d := by
    simp_all
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors P)
    (hm : m ∈ divisors P) :
    k * m ∣ P ∧ k = Nat.gcd d (k * m) ∧ (HPow.hPow ((k * m)) 2) ≤ y ↔
    (HPow.hPow ((k * m)) 2) ≤ y ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · rcases hkd with ⟨r, hr⟩
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by aesop (config := { enableSimp := false }) (rule_sets := [Divisibility]))] at h
      rw [hr, coprime_comm, Nat.coprime_mul_iff_left]
      constructor
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by aesop (config := { enableSimp := false }) (rule_sets := [Divisibility]))
    · exact h.1

private theorem selbergBoundingSum_ge_hcsp_sol {d : ℕ} (hdP : d ∣ P) :
    S ≥ γ d * ↑(μ d) * S := by
  calc
  _ = (∑ k ∈ divisors P, ∑ l ∈ divisors P, if k = d.gcd l ∧ (HPow.hPow l 2) ≤ y then g l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [←Aux.sum_intro]
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), s.prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors P,
          if k ∣ d then
            g k * ∑ m ∈ divisors P, if (HPow.hPow ((k * m)) 2) ≤ y ∧ m.Coprime d then g m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [ite_eq_right]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k P]
    · rw [sum_congr rfl]; intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · apply s._helper hkd hk hm
      · intro h
        apply s.selbergTerms_mult.2
        rw [coprime_comm]
        apply h.2.coprime_dvd_right hkd
    · intro l _ hkl
      apply ite_eq_right
      push Not; intro h; exfalso
      rw [h] at hkl
      exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors P, if k ∣ d
          then g k * ∑ m ∈ divisors P, if (HPow.hPow ((d * m)) 2) ≤ y ∧ m.Coprime d then g m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        trans ((HPow.hPow ((d*m)) 2):ℝ)
        · norm_cast
          gcongr
          refine Nat.le_of_dvd ?_ hkd
          apply Nat.pos_of_ne_zero
          apply ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP
        exact h.1
      · refine le_of_lt <| s.selbergTerms_pos m <| dvd_of_mem_divisors hm
      · rfl
    · apply sum_nonneg; intro m hm
      split_ifs
      · apply le_of_lt <| s.selbergTerms_pos m <| dvd_of_mem_divisors hm
      · rfl
    · exact le_of_lt <| s.selbergTerms_pos k <| Trans.trans hkd hdP
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, s.conv_selbergTerms_eq_selbergTerms_mul_nu hdP]
    trans (S * S⁻¹ * (HPow.hPow ((μ d:ℝ)) 2) * (ν d)⁻¹ * g d *
      (∑ m ∈ divisors P, if (HPow.hPow ((d*m)) 2) ≤ y ∧ Coprime m d then g m else 0))
    · rw [mul_inv_cancel₀ s.selbergBoundingSum_ne_zero, ←Int.cast_pow,
        moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
    dsimp only [selbergWeights]; rw [ite_eq_left hdP]
    ring

end SS4SelbergSieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selbergBoundingSum_ge : type_of% @HughesCSP.SS4SelbergSieve.selbergBoundingSum_ge_hcsp_sol := @HughesCSP.SS4SelbergSieve.selbergBoundingSum_ge_hcsp_sol
