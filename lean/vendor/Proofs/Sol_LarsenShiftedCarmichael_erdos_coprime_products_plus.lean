/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.erdos_coprime_products_plus`, Prove2Me theorem 36787dc1-f0f3-5cb1-80d6-c69d231015c6
  https://prove2.me/theorems/36787dc1-f0f3-5cb1-80d6-c69d231015c6
Submission b3089dc5-7459-4bdc-82a0-251b00c795a2 by vincentmele,
  submitted 2026-12-30 22:39 UTC, accepted 2026-12-30 22:41 UTC.
Statement by vincentmele, published 2026-12-30 22:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 22:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_erdos_coprime_products_plus`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246q_plus_key

open LarsenShiftedCarmichael

namespace QEP

/-- the ψ-admissible finite sets of odd primes: no element divides another plus one. -/
private def Adm (S : Finset ℕ) : Prop :=
  (∀ q ∈ S, q.Prime ∧ 3 ≤ q) ∧ ∀ q ∈ S, ∀ q' ∈ S, ¬ q ∣ q' + 1

private lemma unbounded : ∀ L : ℝ, ∃ S : Finset ℕ, Adm S ∧ L ≤ ∑ q ∈ S, 1 / ((q : ℝ) - 1) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨L, hL⟩ := hcon
  set V : Set ℝ := {x | ∃ S : Finset ℕ, Adm S ∧ x = ∑ q ∈ S, 1 / ((q : ℝ) - 1)} with hV
  have hne : V.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  have hbdd : BddAbove V := ⟨L, by
    rintro x ⟨S, hS, rfl⟩
    exact (hL S hS).le⟩
  set M : ℝ := max L 1 with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨δ, hδ, hkey⟩ := p246q_plus_key M hM0
  have hlt : sSup V - δ < sSup V := by linarith
  obtain ⟨x, ⟨S, hS, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne hlt
  have hSM : ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M := (hL S hS).le.trans (le_max_left _ _)
  obtain ⟨T, hdisj, hT, hvalid, hδT⟩ := hkey S hS.1 hS.2 hSM
  have hAdm : Adm (S ∪ T) := ⟨by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact hS.1 q h
    · exact hT q h, hvalid⟩
  have hmem : (∑ q ∈ S ∪ T, 1 / ((q : ℝ) - 1)) ∈ V := ⟨S ∪ T, hAdm, rfl⟩
  have hle := le_csSup hbdd hmem
  rw [Finset.sum_union hdisj] at hle
  linarith

end QEP

open QEP in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_erdos_coprime_products_plus (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime Q (∏ p ∈ Q.primeFactors, (p + 1)) ∧
      (Nat.totient Q : ℝ) / Q < ε := by
  classical
  obtain ⟨S, ⟨hS, hvalid⟩, hSL⟩ := unbounded (2 * (-Real.log ε) + 1)
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  set Q : ℕ := ∏ q ∈ S, q with hQ
  have hQsq : Squarefree Q := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hSp p hp).squarefree)
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hSp p hp) (hSp q hq)).mpr hpq
  have hpf : Q.primeFactors = S := Nat.primeFactors_prod hSp
  have hQ0 : Q ≠ 0 := hQsq.ne_zero
  have hphi : Nat.totient Q = ∏ q ∈ S, (q - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hpf]
    have : Q / ∏ p ∈ S, p = 1 := by
      rw [← hQ]; exact Nat.div_self (Nat.pos_of_ne_zero hQ0)
    rw [this, one_mul]
  refine ⟨Q, ?_, hQsq, ?_, ?_⟩
  · refine Finset.prod_induction _ Odd (fun a b => Odd.mul) odd_one (fun q hq => ?_)
    exact (hSp q hq).odd_of_ne_two (by have := (hS q hq).2; omega)
  · apply Nat.coprime_of_dvd
    intro r hr hrQ hrpsi
    have hrS : r ∈ S := by
      rw [← hpf]
      exact Nat.mem_primeFactors.mpr ⟨hr, hrQ, hQ0⟩
    rw [hpf] at hrpsi
    obtain ⟨q', hq', hrq'⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp hrpsi
    exact hvalid r hrS q' hq' hrq'
  · -- φ(Q)/Q = ∏ (1 - 1/q) ≤ exp (-Σ 1/q)
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    have hq3 : ∀ q ∈ S, (3 : ℝ) ≤ q := fun q hq => by exact_mod_cast (hS q hq).2
    have hratio : (Nat.totient Q : ℝ) / Q = ∏ q ∈ S, (1 - 1 / (q : ℝ)) := by
      rw [hphi, hQ]
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      have hq1 : 1 ≤ q := (hSp q hq).one_lt.le
      have hq0 : (q : ℝ) ≠ 0 := by have := hq3 q hq; positivity
      rw [Nat.cast_sub hq1]
      push_cast
      field_simp
    rw [hratio]
    have h1 : ∏ q ∈ S, (1 - 1 / (q : ℝ)) ≤ ∏ q ∈ S, Real.exp (-(1 / (q : ℝ))) := by
      apply Finset.prod_le_prod
      · intro q hq
        have := hq3 q hq
        have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · intro q _
        linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
    have h2 : ∏ q ∈ S, Real.exp (-(1 / (q : ℝ))) = Real.exp (-∑ q ∈ S, 1 / (q : ℝ)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have h3 : (∑ q ∈ S, 1 / ((q : ℝ) - 1)) ≤ 2 * ∑ q ∈ S, 1 / (q : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have := hq3 q hq
      rw [show 2 * (1 / (q : ℝ)) = 2 / q by ring, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h4 : Real.exp (-∑ q ∈ S, 1 / (q : ℝ)) ≤ Real.exp (-(2 * (-Real.log ε) + 1) / 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h5 : Real.exp (-(2 * (-Real.log ε) + 1) / 2) < ε := by
      have : -(2 * (-Real.log ε) + 1) / 2 = Real.log ε - 1 / 2 := by ring
      rw [this, Real.exp_sub, Real.exp_log hε]
      have : 1 < Real.exp (1 / 2) := by linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
      rw [div_lt_iff₀ (Real.exp_pos _)]
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h4
      _ < ε := h5
