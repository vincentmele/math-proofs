import Mathlib
import PWExistStatement
import PWExist2b78
import PWExist2bProp74
import PWExist2a
import PWBases
import PWStable
import P1_chi
import P2a_adm
import P2b_flip
import P2c_l77
import P3_core
import P4a_defs
import P4b_reduc

namespace PW2a

/-! ### Theorem 1.8 of the paper for the covered bases -/

/-- A set with more than `x^{1/108-ε}` elements up to `x` for every `ε > 0` and all large `x` is nonempty and infinite. -/
lemma infinite_of_count {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ({n : ℕ | (n : ℝ) ≤ x ∧ P n}.ncard : ℝ)) : {n : ℕ | P n}.Infinite := by
  by_contra hinf
  have hfin : {n : ℕ | P n}.Finite := Set.not_infinite.mp hinf
  set S : Set ℕ := {n : ℕ | P n} with hS
  obtain ⟨x₀, hx₀⟩ := h (1 / 216) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 216)).eventually_ge_atTop ((S.ncard : ℝ) + 1))
  set x : ℝ := max x₀ X with hx
  have h1 := hx₀ x (le_max_left _ _)
  have h2 : (S.ncard : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 216) := hX x (le_max_right _ _)
  have h3 : (1 : ℝ) / 108 - 1 / 216 = 1 / 216 := by norm_num
  rw [h3] at h1
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ P n} ⊆ S := fun n hn => hn.2
  have h4 : ({n : ℕ | (n : ℝ) ≤ x ∧ P n}.ncard : ℝ) ≤ S.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  linarith

lemma nonempty_of_count {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ({n : ℕ | (n : ℝ) ≤ x ∧ P n}.ncard : ℝ)) : ∃ n : ℕ, P n := by
  obtain ⟨x₀, hx₀⟩ := h (1 / 216) (by norm_num)
  have h1 := hx₀ (max x₀ 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < (max x₀ 1) ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _
  have hne : {n : ℕ | (n : ℝ) ≤ max x₀ 1 ∧ P n}.ncard ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
    linarith
  obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact ⟨n, hn.2⟩

/-- **Theorem 1.8 of the paper for the covered bases**, without the hypothesis (i), which the proof does not use
((iii★) implies (i), the paper, §4). -/
theorem thm18_noH (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hcov : EvenCovered a) (hev : Even (Nat.gcd r m)) (hIII : CondIIIstar' a r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨M, R, G, t, L, Q, hM, hmM, hRr, hG0, hGev, hGM, hGR, ht, htc, hL0, hL, htl, hta, hcg, hQdef, hQ4, hQ0, hR⟩ :=
    reduc_even h94 ha hm hcov hev hIII
  obtain ⟨x₀, hx₀⟩ := core_even h74 h78 ha hM hG0 hGev hGM hGR ht htc hL0 hL htl hta hcg hQdef hQ4 hQ0 hR ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  refine lt_of_lt_of_le (hx₀ x hx) ?_
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ IsPseudoprime a n} ⊆ T := by
    rintro n ⟨h1, h2, h3⟩
    exact ⟨h1, ((h2.of_dvd hmM).trans hRr), h3⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem theorem18Covered_of (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) : Theorem18Covered := by
  intro a r m ha hm hcov hev _ hIII ε hε
  exact thm18_noH h74 h78 h94 ha hm hcov hev hIII ε hε

/-! ### From Lemma 7.8 to its trivial-character form (for Theorem 1.7 in the odd classes) -/

lemma isUnit_intCast_of_gcd {q : ℕ} {x : ℤ} (h : Int.gcd x q = 1) : IsUnit (x : ZMod q) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  have : (u : ZMod q) * (x : ZMod q) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod q)) huv
    simpa using this
  exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)

theorem lemma78Trivial_of (h78 : PW.Lemma78) : PW.Lemma78Trivial := by
  intro q α G hq h4 hα hG _ hR
  obtain ⟨k, u, hk, hu, hp⟩ := hR
  have hR' : PW.RStarChi q (1 : DirichletCharacter ℂ q) α := by
    refine ⟨k, u, hk, fun i => ⟨(hu i).1, (hu i).2.1, (hu i).2.2, ?_⟩, hp⟩
    have hunit : IsUnit ((u i : ℤ) : ZMod q) := isUnit_intCast_of_gcd (hu i).1
    rw [MulChar.one_apply hunit]
  obtain ⟨P, hP⟩ := (h78 q 1 α G hq h4 (one_pow 2) hα hG).mp hR'
  obtain ⟨hsq, hodd', hcop, hcard, hpr, hLa, hLb, hLc, hinv, hsqm⟩ := hP
  exact ⟨P, hsq, hodd', hcop, hcard, fun p hp => ⟨(hpr p hp).1, (hpr p hp).2.1⟩, hLa, hLb, hLc, hinv, hsqm⟩

theorem prop74Odd_of (h74 : PW.Prop74) : PW.Prop74Odd := by
  intro m q₀ a₀ ℓ₀ hm _ hq hqe hg1 hg2 hl
  exact h74 m q₀ a₀ ℓ₀ hm hq hqe hg1 hg2 hl

/-- Theorem 1.7 of the paper for the odd-covered bases, from the stage-2b theorems (Proposition 7.4 for every `m`, Lemma 7.8) instead of
the stage-1 theorems. -/
theorem theorem17Covered' (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) : Theorem17Covered :=
  theorem17Covered_of (prop74Odd_of h74) (lemma78Trivial_of h78) h94

end PW2a
