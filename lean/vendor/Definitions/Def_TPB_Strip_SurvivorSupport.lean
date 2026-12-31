/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Strip_SurvivorSupport`, Prove2Me definition 00fed971-5201-5c15-90a6-59e782e49cbe
  https://prove2.me/api/v1/definitions/00fed971-5201-5c15-90a6-59e782e49cbe
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:46 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Strip_SurvivorRosser
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section
variable {X : ℕ} {D : Finset ℕ → ℝ} {s : Finset ℕ}
theorem arithmetic (h : ∀ q ∈ s, Nat.Prime q) :
    Squarefree (modulus s) ∧ (modulus s).totient = ∏ q ∈ s, (q-1) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q s hq ih =>
    have pr := h q (mem_insert_self _ _)
    have sub : ∀ p ∈ s, Nat.Prime p := fun p hp => h _ (mem_insert_of_mem hp)
    have cp : q.Coprime (modulus s) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro e
      have nz : 0 < modulus s := prod_pos (fun p hp => (sub p hp).pos)
      have mem := Nat.mem_primeFactors.mpr ⟨pr,e,nz.ne'⟩
      unfold modulus at mem
      rw [Nat.primeFactors_prod sub] at mem
      exact hq mem
    obtain ⟨sf,eq⟩ := ih sub
    have d : modulus (insert q s) = q * modulus s := prod_insert hq
    rw [d,Nat.squarefree_mul cp,Nat.totient_mul cp,Nat.totient_prime pr,eq,prod_insert hq]
    exact ⟨⟨pr.prime.squarefree,sf⟩,rfl⟩
theorem unique (X : ℕ) (D : Finset ℕ → ℝ) :
    Set.InjOn modulus ↑(sets X D) := by
  intro s m t n e
  exact (factors m).symm.trans ((congrArg Nat.primeFactors e).trans (factors n))
end
end Strip.Survivor
end
