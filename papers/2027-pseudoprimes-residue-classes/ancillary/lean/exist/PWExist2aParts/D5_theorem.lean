import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import A
import C1
import C2
import C3
import C4
import D1
import D2
import D3
import D4

namespace PW2a

/-- Theorem 1.7 of the paper for the odd-covered bases, from Proposition 7.4 for odd `m` (`h74`), Lemma 7.8 with the
trivial character (`h78`) and Lemma 7.7 with `a = 1` (`h94`). -/
theorem theorem17Covered_of (h74 : PW.Prop74Odd) (h78 : PW.Lemma78Trivial) (h94 : Res94) :
    Theorem17Covered := by
  intro a r m ha hm hcov hodd hH hG ε hε
  have hodd' : Odd (Nat.gcd r m) := Nat.not_even_iff_odd.mp hodd
  obtain ⟨M, R, G, t, hM, hmM, hRr, hG0, hGodd, hGM, hGR, ht, htc, htl, ht12, hcg⟩ :=
    reduc ha hm hcov hodd' hH hG
  obtain ⟨x₀, hx₀⟩ := core h74 h78 h94 ha hM hG0 hGodd hGM hGR ht htc htl ht12 hcg ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  refine lt_of_lt_of_le (hx₀ x hx) ?_
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n} ⊆ T := by
    rintro n ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ((h2.of_dvd hmM).trans hRr), h3, h4⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

/-- A set of natural numbers with at least `x^{1/216}` elements below `x`, for all large `x`, is infinite. -/
theorem corollaryOddCovered_of (h : Theorem17Covered) : CorollaryOddCovered := by
  intro a r m ha hm hcov hodd hcond
  obtain ⟨hH, hG, -⟩ := hcond
  by_contra hinf
  have hfin : {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Finite := Set.not_infinite.mp hinf
  set S : Set ℕ := {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n} with hS
  obtain ⟨x₀, hx₀⟩ := h a r m ha hm hcov hodd hH hG (1 / 216) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 216)).eventually_ge_atTop ((S.ncard : ℝ) + 1))
  set x : ℝ := max x₀ X with hx
  have h1 := hx₀ x (le_max_left _ _)
  have h2 : (S.ncard : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 216) := hX x (le_max_right _ _)
  have h3 : (1 : ℝ) / 108 - 1 / 216 = 1 / 216 := by norm_num
  rw [h3] at h1
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} ⊆ S :=
    fun n hn => ⟨hn.2.1, hn.2.2.2⟩
  have h4 : ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ) ≤ S.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  linarith

end PW2a
