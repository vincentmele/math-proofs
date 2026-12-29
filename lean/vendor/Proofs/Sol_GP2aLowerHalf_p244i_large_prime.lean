/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244i_large_prime`, Prove2Me theorem bc50bbbb-1792-52ca-911c-da76a5d2157d
  https://prove2.me/theorems/bc50bbbb-1792-52ca-911c-da76a5d2157d
Submission 9b589820-a194-4ca8-a82a-61118c98d8df by vincentmele,
  submitted 2026-12-27 13:20 UTC, accepted 2026-12-27 13:22 UTC.
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244i_large_prime`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

open Finset

namespace P244I

/-- `∑_{N < n ≤ M} 1/(n(n-1)) ≤ 1/N`, by telescoping. -/
private lemma telescope (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    ∑ n ∈ Finset.Ioc N M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (N : ℝ) := by
  rcases le_or_gt M N with h | h
  · rw [Finset.Ioc_eq_empty_of_le h]; simp
  · have key : ∀ M, N ≤ M →
        ∑ n ∈ Finset.Ioc N M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / (N : ℝ) - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        rw [Finset.sum_Ioc_succ_top hM, ih]
        have hM0 : (0 : ℝ) < M := by
          have : 1 ≤ M := le_trans hN hM
          exact_mod_cast this
        push_cast
        rw [add_sub_cancel_right]
        field_simp
        ring
    rw [key M h.le]
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith

private lemma carm_cong (n p : ℕ) (hn : ABCarmichael.IsABCarmichael 1 1 n) (hp : p.Prime) (hpn : p ∣ n) :
    p < n ∧ (p * (p - 1)) ∣ (n - p) := by
  obtain ⟨hn1, hnp, hsq, hne, hdiv⟩ := hn
  have hp2 := hp.two_le
  have hpn' : p ≤ n := Nat.le_of_dvd (by omega) hpn
  have hlt : p < n := lt_of_le_of_ne hpn' (fun h => hnp (h ▸ hp))
  refine ⟨hlt, ?_⟩
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩
  have h1 := hdiv p hmem
  have h2 : (p - 1) ∣ (n - 1) := by
    have : (((p - 1 : ℕ)) : ℤ) ∣ (((n - 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simpa using h1
    exact_mod_cast this
  have h3 : (p - 1) ∣ (n - p) := by
    have := Nat.dvd_sub h2 (dvd_refl (p - 1))
    have e : n - 1 - (p - 1) = n - p := by omega
    rwa [e] at this
  have h4 : p ∣ (n - p) := Nat.dvd_sub hpn dvd_rfl
  have hcop : Nat.Coprime p (p - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact hcop.mul_dvd_of_dvd_of_dvd h4 h3

end P244I

open P244I in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244i_large_prime (x s : ℝ) (hx : 1 ≤ x) (h2 : 2 ≤ x ^ s) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℝ) ≤ x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)}.ncard : ℝ) ≤ 2 * x ^ (1 - s) := by
  have hx0 : 0 < x := by linarith
  set N := ⌊x ^ s⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast h2)
  have hNle : (N : ℝ) ≤ x ^ s := Nat.floor_le (by linarith)
  have hNge : x ^ s / 2 ≤ N := by
    have := Nat.lt_floor_add_one (x ^ s)
    linarith
  set P : Finset ℕ := (Finset.Ioc N ⌊x⌋₊).filter Nat.Prime with hP
  set U : Finset ℕ := P.biUnion (fun p =>
    (Finset.Icc 1 ⌊x / ((p * (p - 1) : ℕ) : ℝ)⌋₊).image (fun j => p + j * (p * (p - 1)))) with hU
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℝ) ≤ x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)} ⊆ ↑U := by
    intro n hn
    obtain ⟨hnC, hnx, p, hp, hpn, hps⟩ := hn
    obtain ⟨hlt, hdvd⟩ := carm_cong n p hnC hp hpn
    have hp2 := hp.two_le
    have hpN : N < p := by
      have : (N : ℝ) < p := lt_of_le_of_lt hNle hps
      exact_mod_cast this
    have hpx : p ≤ ⌊x⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hlt.le) hnx)
    obtain ⟨j, hj⟩ := hdvd
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; omega
      · exact h
    have hnj : n = p + j * (p * (p - 1)) := by
      have : n - p = p * (p - 1) * j := hj
      have e : p * (p - 1) * j = j * (p * (p - 1)) := by ring
      omega
    simp only [hU, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_image, Finset.mem_Icc]
    refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hpN, hpx⟩, hp⟩, j, ⟨hj1, ?_⟩, hnj.symm⟩
    apply Nat.le_floor
    rw [le_div_iff₀ (by have : 0 < p * (p - 1) := by apply Nat.mul_pos <;> omega
                        exact_mod_cast this)]
    have : (n : ℝ) = p + j * ((p * (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnj
    nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hcard : ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℝ) ≤ x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)}.ncard : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet U)).trans (by rw [Set.ncard_coe_finset])
  refine hcard.trans ?_
  have h1 : U.card ≤ ∑ p ∈ P, ⌊x / ((p * (p - 1) : ℕ) : ℝ)⌋₊ := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
    refine Finset.card_image_le.trans ?_
    simp
  have h2' : (U.card : ℝ) ≤ ∑ p ∈ P, x * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have h1' : (U.card : ℝ) ≤ ((∑ p ∈ P, ⌊x / ((p * (p - 1) : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    push_cast
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.1 hp).2
    have hp2 := hpp.two_le
    have hK : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hKpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      nlinarith
    rw [hK]
    calc ((⌊x / ((p : ℝ) * ((p : ℝ) - 1))⌋₊ : ℕ) : ℝ) ≤ x / ((p : ℝ) * ((p : ℝ) - 1)) :=
          Nat.floor_le (by positivity)
      _ = x * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
  have h3 : ∑ p ∈ P, x * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      x * ∑ n ∈ Finset.Ioc N ⌊x⌋₊, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun n hn _ => ?_)) hx0.le
    have : (2 : ℝ) < n := by
      have := (Finset.mem_Ioc.1 hn).1
      exact_mod_cast (by omega : 2 < n)
    have : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    positivity
  have h4 := telescope N (by omega) ⌊x⌋₊
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h5 : x * (1 / (N : ℝ)) ≤ 2 * x ^ (1 - s) := by
    rw [Real.rpow_sub hx0, Real.rpow_one]
    have hxs : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
    rw [mul_one_div, div_le_iff₀ hNpos]
    have : x / x ^ s * 2 * N ≥ x / x ^ s * x ^ s := by nlinarith [div_pos hx0 hxs]
    rw [div_mul_cancel₀ _ hxs.ne'] at this
    nlinarith
  calc (U.card : ℝ) ≤ _ := h2'
    _ ≤ _ := h3
    _ ≤ x * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left h4 hx0.le
    _ ≤ _ := h5
