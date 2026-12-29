/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.counterexample_of_cubic_class`, Prove2Me theorem a2142835-0c67-5f1c-bfa5-228c182ec228
  https://prove2.me/theorems/a2142835-0c67-5f1c-bfa5-228c182ec228
Submission 87199528-bad1-47ab-914d-0b425a16843a by vincentmele,
  submitted 2026-12-24 16:46 UTC, accepted 2026-12-24 16:47 UTC.
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_counterexample_of_cubic_class`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_frobenius_congruence
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_HigherCarmichael_counterexample_of_cubic_class (n r c : ℕ) (hr : r.Prime) (hcr : c < r)
    (hc3 : c ^ 3 % r = 1) (hc1 : c ≠ 1) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hp : ∀ p ∈ n.primeFactors, p % r = c ∧ (p ^ 3 - 1) ∣ (n - p)) :
    n % r = c ∧ HigherCarmichael.IsAgrawalCounterexample r n := by
  have hr1 : 1 < r := hr.one_lt
  have hc3' : c ^ 3 ≡ 1 [MOD r] := by
    unfold Nat.ModEq; rw [hc3, Nat.mod_eq_of_lt hr1]
  -- every prime factor p satisfies r ∣ p^3 - 1 and r ∣ n - p
  have hdiv : ∀ p ∈ n.primeFactors, r ∣ p ^ 3 - 1 := by
    intro p hpm
    have hpc := (hp p hpm).1
    have hp3 : p ^ 3 ≡ 1 [MOD r] := by
      have : p ^ 3 ≡ c ^ 3 [MOD r] := (by unfold Nat.ModEq; rw [hpc, Nat.mod_eq_of_lt hcr] : p ≡ c [MOD r]).pow 3
      exact this.trans hc3'
    have hpos : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hpm)
    exact (Nat.modEq_iff_dvd' hpos).mp hp3.symm
  obtain ⟨p, hpm⟩ : n.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]; exact h1
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
  have hnpos : 0 < n := by omega
  have hple : p ≤ n := Nat.le_of_dvd hnpos hpn
  have hnp_r : r ∣ n - p := (hdiv p hpm).trans (hp p hpm).2
  have hnmod : n % r = c := by
    have : p ≡ n [MOD r] := (Nat.modEq_iff_dvd' hple).mpr hnp_r
    have h2 : n % r = p % r := this.symm
    rw [h2]; exact (hp p hpm).1
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc3
  have hcop : Nat.Coprime n r := by
    rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
    intro hd
    have : n % r = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  refine ⟨hnmod, h1, hnp, hcop, ?_, ?_⟩
  · have hfrob := HigherCarmichael.frobenius_congruence n r 3 hsq hr.pos hcop
      (fun p hpm => ⟨hdiv p hpm, (hp p hpm).2⟩) (-1)
    have e1 : (Polynomial.X + Polynomial.C (((-1 : ℤ) : ZMod n))) = (Polynomial.X - 1 : Polynomial (ZMod n)) := by
      simp [sub_eq_add_neg]
    have e2 : (Polynomial.X ^ n + Polynomial.C (((-1 : ℤ) : ZMod n))) = (Polynomial.X ^ n - 1 : Polynomial (ZMod n)) := by
      simp [sub_eq_add_neg]
    rw [e1, e2] at hfrob
    exact hfrob
  · intro hsqm
    have hn2 : n ^ 2 ≡ c ^ 2 [MOD r] := by
      have : n ≡ c [MOD r] := by unfold Nat.ModEq; rw [hnmod, Nat.mod_eq_of_lt hcr]
      exact this.pow 2
    have hc2 : c ^ 2 ≡ 1 [MOD r] := hn2.symm.trans hsqm
    have hcc : c ≡ 1 [MOD r] := by
      have h4 : c * c ^ 2 ≡ c * 1 [MOD r] := hc2.mul_left c
      have h3 : c ^ 3 = c * c ^ 2 := by ring
      rw [← h3, mul_one] at h4
      exact h4.symm.trans hc3'
    unfold Nat.ModEq at hcc
    rw [Nat.mod_eq_of_lt hcr, Nat.mod_eq_of_lt hr1] at hcc
    exact hc1 hcc
