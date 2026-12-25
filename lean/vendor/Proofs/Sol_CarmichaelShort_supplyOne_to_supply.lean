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
