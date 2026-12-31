/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_lemma_11`, Prove2Me theorem 6052ce2e-94b8-5c3b-85e2-78c6cab5952f
  https://prove2.me/theorems/6052ce2e-94b8-5c3b-85e2-78c6cab5952f
Submission 08f31b01-351b-47f0-8fc6-32795d7d6ea5 by vincentmele,
  submitted 2026-12-30 01:03 UTC, accepted 2026-12-30 01:04 UTC.
Statement by vincentmele, published 2026-12-30 00:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_11`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Larsen's Lemma 11 in a quantitative form

For a set `S` of primes, all at least `m`, `φ(∏ S) = ∏ (q - 1) = ∏ q · ∏ (1 - 1/q) ≥ ∏ q · (1 - Σ 1/q)
≥ ∏ q · (1 - |S|/m)`: the proportion of non-units modulo `∏ S` is at most `|S|/m`.
-/

namespace LarsenShiftedCarmichael

open Finset

private theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    (((∏ q ∈ S, q).totient : ℕ) : ℝ) = ∏ q ∈ S, ((q : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hap : a.Prime := hS a (Finset.mem_insert_self a S)
    have hcop : Nat.Coprime a (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hap (hS' q hq)).2 (fun h => ha (h ▸ hq))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hap, Finset.prod_insert ha]
    push_cast [Nat.cast_sub hap.one_lt.le]
    rw [ih hS']

private theorem prod_one_sub_ge (S : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1) :
    1 - ∑ q ∈ S, x q ≤ ∏ q ∈ S, (1 - x q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hx' : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1 := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have ha' := hx a (Finset.mem_insert_self a S)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih hx'
    have hs0 : 0 ≤ ∑ q ∈ S, x q := Finset.sum_nonneg fun q hq => (hx' q hq).1
    calc 1 - (x a + ∑ q ∈ S, x q) ≤ (1 - x a) * (1 - ∑ q ∈ S, x q) := by nlinarith
      _ ≤ (1 - x a) * ∏ q ∈ S, (1 - x q) := mul_le_mul_of_nonneg_left h1 (by linarith)

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_11 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (m : ℝ) (hm : 0 < m)
    (hmq : ∀ q ∈ S, m ≤ (q : ℝ)) :
    (1 - (S.card : ℝ) / m) * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (((∏ q ∈ S, q).totient : ℕ) : ℝ) := by
  rw [totient_prod_primes S hS]
  have hq0 : ∀ q ∈ S, (0 : ℝ) < q := fun q hq => by exact_mod_cast (hS q hq).pos
  have hx : ∀ q ∈ S, 0 ≤ 1 / (q : ℝ) ∧ 1 / (q : ℝ) ≤ 1 := fun q hq =>
    ⟨by have := hq0 q hq; positivity, by
      rw [div_le_one (hq0 q hq)]; exact_mod_cast (hS q hq).one_lt.le⟩
  have h1 := prod_one_sub_ge S (fun q => 1 / (q : ℝ)) hx
  have h2 : ∑ q ∈ S, 1 / (q : ℝ) ≤ (S.card : ℝ) / m := by
    calc ∑ q ∈ S, 1 / (q : ℝ) ≤ ∑ q ∈ S, 1 / m :=
          Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le hm (hmq q hq)
      _ = (S.card : ℝ) / m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have e : ∏ q ∈ S, ((q : ℝ) - 1) = (∏ q ∈ S, (1 - 1 / (q : ℝ))) * ∏ q ∈ S, (q : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have := (hq0 q hq).ne'
    field_simp
  rw [e]
  push_cast
  have hP : 0 ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_nonneg fun q hq => (hq0 q hq).le
  exact mul_le_mul_of_nonneg_right (by linarith) hP
