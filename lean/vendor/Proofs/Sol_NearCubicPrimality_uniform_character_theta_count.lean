/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `NearCubicPrimality.uniform_character_theta_count`, Prove2Me theorem fbb945c5-ae43-5afa-a6e0-cd20c846f16a
  https://prove2.me/theorems/fbb945c5-ae43-5afa-a6e0-cd20c846f16a
Submission fda0df16-e28b-4d00-a0a4-6cbd008d44c6 by Chengu Wang,
  submitted 2026-12-20 07:43 UTC, accepted 2026-12-20 07:48 UTC.
Statement by Chengu Wang, published 2026-12-20 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-20 07:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_NearCubicPrimality_uniform_character_theta_count`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Theorems.Thm_NearCubicPrimality_uniform_character_psi_count
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open NearCubicPrimality
open scoped BigOperators
set_option maxHeartbeats 600000

theorem _root_.P2MRelease.sol_NearCubicPrimality_uniform_character_theta_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 2 ≤ x →
      ‖(∑ r ∈ Finset.Icc 0 ⌊x⌋₊, if Nat.Prime r then ((Real.log r:ℝ):ℂ) * χ (r:ZMod M) else 0) -
        (if χ = 1 then (x:ℂ) else 0)‖ ≤ C * Real.sqrt x * Real.log x * Real.log ((M:ℝ)*x) := by
  classical
  obtain ⟨C,hC,hψ⟩ := uniform_character_psi_count hGRH
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C+4*|D|,by positivity,?_⟩
  intro M inst χ x hx
  let P := Finset.Icc 0 ⌊x⌋₊
  let a (r : ℕ) : ℝ := if Nat.Prime r then Real.log r else 0
  let b (r : ℕ) : ℝ := ArithmeticFunction.vonMangoldt r
  let t : ℂ := ∑ r ∈ P, (a r:ℂ)*χ (r:ZMod M)
  let s : ℂ := ∑ r ∈ P, (b r:ℂ)*χ (r:ZMod M)
  let main : ℂ := if χ=1 then (x:ℂ) else 0
  have hψ' : ‖s-main‖ ≤ C*Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := hψ M χ x hx
  have hab (r : ℕ) : a r ≤ b r := by
    unfold a b
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hsum : ‖s-t‖ ≤ Chebyshev.psi x-Chebyshev.theta x := by
    simp only [s,t,← Finset.sum_sub_distrib,← sub_mul,← Complex.ofReal_sub]
    calc
      _ ≤ ∑ r ∈ P, ‖((b r-a r:ℝ):ℂ)*χ (r:ZMod M)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ P, (b r-a r) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hab r))]
        simpa using mul_le_mul_of_nonneg_left (χ.norm_le_one (r:ZMod M)) (sub_nonneg.mpr (hab r))
      _ = _ := by
        rw [Finset.sum_sub_distrib,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Finset.sum_filter]
  have hlog : (1:ℝ)/2 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hx
    linarith [Real.log_two_gt_d9]
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hlogM : Real.log x ≤ Real.log ((M:ℝ)*x) := Real.log_le_log (by linarith) (by nlinarith [mul_nonneg (show 0 ≤ (M:ℝ)-1 by linarith) (show 0 ≤ x by linarith)])
  have hprod : (1:ℝ) ≤ 4*Real.log x*Real.log ((M:ℝ)*x) := by
    have h := mul_le_mul hlog (show (1:ℝ)/2 ≤ Real.log ((M:ℝ)*x) by linarith) (by norm_num : 0 ≤ (1:ℝ)/2) (show 0 ≤ Real.log x by linarith)
    nlinarith
  have hsmall : ‖s-t‖ ≤ 4*|D| * Real.sqrt x*Real.log x*Real.log ((M:ℝ)*x) := by
    calc
      _ ≤ Chebyshev.psi x-Chebyshev.theta x := hsum
      _ ≤ D*Real.sqrt x := hD x
      _ ≤ |D| * Real.sqrt x := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ |D| * Real.sqrt x by positivity)]
  have ht : (∑ r ∈ P, if Nat.Prime r then ((Real.log r:ℝ):ℂ)*χ (r:ZMod M) else 0) = t := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hp : Nat.Prime r <;> simp [a,hp]
  change ‖(∑ r ∈ P, if Nat.Prime r then ((Real.log r:ℝ):ℂ)*χ (r:ZMod M) else 0)-main‖ ≤ _
  rw [ht]
  have htri := norm_sub_le t s -- use triangle on the split error
  have h := norm_add_le (t-s) (s-main)
  rw [show t-s+(s-main)=t-main by ring, norm_sub_rev t s] at h
  linarith
