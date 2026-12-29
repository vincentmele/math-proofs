/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_omega`, Prove2Me theorem fea372d1-c7c5-5cf2-befb-75ce9b25c737
  https://prove2.me/theorems/fea372d1-c7c5-5cf2-befb-75ce9b25c737
Submission 4038c054-e02c-46c6-a453-c9a4531f7383 by vincentmele,
  submitted 2026-12-27 13:15 UTC, accepted 2026-12-27 13:17 UTC.
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_omega`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_omega (Y : ℝ) (hY : 1 < Y) (M : ℕ) (hM : 1 ≤ M) :
    (M.primeFactors.filter (fun q : ℕ => Real.sqrt Y < q)).card ≤ ctrlOmega0 Y M := by
  classical
  set F : Finset ℕ := M.primeFactors.filter (fun q : ℕ => Real.sqrt Y < q) with hF
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hY0 : 0 < Y := by linarith
  have hsq : 1 < Real.sqrt Y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hY
  have hFprime : ∀ q ∈ F, q.Prime ∧ q ∣ M ∧ Real.sqrt Y < q := by
    intro q hq
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at hq
    exact ⟨hq.1.1, hq.1.2.1, hq.2⟩
  have hprod : ∏ q ∈ F, q ∣ M := by
    refine Finset.prod_primes_dvd M (fun q hq => (hFprime q hq).1.prime) (fun q hq => (hFprime q hq).2.1)
  have hle : ∏ q ∈ F, q ≤ M := Nat.le_of_dvd (by omega) hprod
  have hleR : ((∏ q ∈ F, q : ℕ) : ℝ) ≤ M := by exact_mod_cast hle
  have hlow : Real.sqrt Y ^ F.card ≤ ((∏ q ∈ F, q : ℕ) : ℝ) := by
    push_cast
    calc Real.sqrt Y ^ F.card = ∏ _q ∈ F, Real.sqrt Y := by simp
      _ ≤ ∏ q ∈ F, (q : ℝ) :=
          Finset.prod_le_prod (fun q _ => by linarith) (fun q hq => (hFprime q hq).2.2.le)
  have h1 : Real.sqrt Y ^ F.card ≤ M := hlow.trans hleR
  have h2 : (F.card : ℝ) * Real.log (Real.sqrt Y) ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log (Real.sqrt Y) = Real.log Y / 2 := by
    rw [Real.log_sqrt hY0.le]
  rw [h3] at h2
  have h4 : (F.card : ℝ) ≤ 2 * Real.log M / Real.log Y := by
    rw [le_div_iff₀ hlogY]; linarith
  unfold ctrlOmega0
  exact Nat.le_floor h4
