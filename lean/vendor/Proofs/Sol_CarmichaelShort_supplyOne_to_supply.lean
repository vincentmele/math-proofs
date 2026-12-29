/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.supplyOne_to_supply`, Prove2Me theorem be71ec75-f112-5dbb-9435-af9144b5da5a
  https://prove2.me/theorems/be71ec75-f112-5dbb-9435-af9144b5da5a
Submission 81201131-2189-4cbd-9859-97af2353d39d by vincentmele,
  submitted 2026-12-22 22:30 UTC, accepted 2026-12-22 22:31 UTC.
Statement by vincentmele, published 2026-12-22 21:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 22:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_supplyOne_to_supply`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



private theorem supplyOneCount_le (θ x : ℝ) (hx : 9 ≤ x) :
    CarmichaelShort.supplyOneCount θ x ≤ ABCarmichael.supplyCount 1 1 1 θ x := by
  unfold CarmichaelShort.supplyOneCount ABCarmichael.supplyCount
  have hfin : {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
      (∀ q ∈ (((1:ℕ) : ℤ) * p - 1).natAbs.primeFactors, (q : ℝ) ≤ x ^ θ) ∧
      Int.gcd (((1:ℕ) : ℤ) * p - 1) (1:ℕ) = 1}.Finite := by
    apply (Set.finite_le_nat ⌊x⌋₊).subset
    intro p hp
    have : (p : ℝ) ≤ x := hp.2.2.1
    exact Nat.le_floor this
  apply Set.ncard_le_ncard _ hfin
  intro p ⟨hp, h1, h2, h3⟩
  have hs : Real.sqrt x ≤ x / 3 := by
    have h3' : (3:ℝ) ≤ Real.sqrt x := by
      rw [show (3:ℝ) = Real.sqrt 9 by
        rw [show (9:ℝ) = 3^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt hx
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ x by linarith)
    nlinarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  have habs : (((1:ℕ) : ℤ) * p - 1).natAbs = p - 1 := by
    omega
  refine ⟨hp, by linarith, h2, ?_, by simp⟩
  rw [habs]; exact h3

theorem _root_.P2MRelease.sol_CarmichaelShort_supplyOne_to_supply (θ : ℝ) (h : SupplyOne θ) : ABCarmichael.Supply 1 1 1 θ := by
  intro ε hε
  filter_upwards [h ε hε, Filter.eventually_ge_atTop (9:ℝ)] with x hx1 hx2
  exact hx1.trans (by exact_mod_cast supplyOneCount_le θ x hx2)
