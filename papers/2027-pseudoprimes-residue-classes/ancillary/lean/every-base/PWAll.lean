import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWAux2
import PWOdd
import PWEven2

/-!
# Stage 5d (11): the existence theorems for every base

Theorem 1.7 (`g` odd, `PW2a.theorem17_gen_of`, stage 5d (3)) and Theorem 1.8 (`g` even, from `PW2a.reduc_even_gen`, stage 5d (10)) for every base
`a ≥ 2`; the count form of `Target`, the stable form, and Theorem 1.1(a), without the covered-base hypotheses of stage 3.
-/

namespace PW2a

/-- Theorem 1.8 of the paper for every base, without the hypothesis (i). -/
theorem thm18_gen (h74 : PW.Prop74) (h78 : PW.Lemma78) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hev : Even (Nat.gcd r m)) (hIII : CondIIIstar' a r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨M, R, G, t, L, Q, hM, hmM, hRr, hG0, hGev, hGM, hGR, ht, htc, hL0, hL, htl, hta, hcg, hQdef, hQ4, hQ0, hR⟩ :=
    reduc_even_gen ha hm hev hIII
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

/-- `Target` gives the count form, for every base. -/
lemma count_of_target_gen (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hT : PW.Target a r m) : CountForm a r m := by
  intro ε hε
  rcases hT with ⟨hne, hH, hG⟩ | ⟨hev', hIII⟩
  · obtain ⟨x₀, hx₀⟩ := theorem17_gen_of (prop74Odd_of h74) (lemma78Trivial_of h78) h94 a r m ha hm hne hH hG ε hε
    refine ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) ?_⟩
    have hfin : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.Finite :=
      (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
    have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} ⊆
        {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n} :=
      fun n hn => ⟨hn.1, hn.2.1, hn.2.2.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  · exact thm18_gen h74 h78 ha hm hev' hIII ε hε

/-- The stable form, for every base. -/
theorem stable_form_gen (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) :
    ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔ PW.StablePW a r m) ∧
      (PW.StablePW a r m ↔ PW.Target a r m) ∧ (PW.Target a r m ↔ CountForm a r m) := by
  have hA := PWS.theoremA a r m ha hm
  have h12 : PW.StablePW a r m ↔ PW.Target a r m := hA.1.trans hA.2
  have h23 : PW.Target a r m ↔ CountForm a r m :=
    ⟨count_of_target_gen h74 h78 h94 ha hm, fun h => target_of_exists ha hm (exists_of_count h)⟩
  refine ⟨?_, h12, h23⟩
  exact ⟨fun h => h12.mpr (target_of_exists ha hm h), fun h => exists_of_count (h23.mp (h12.mp h))⟩

/-- **Theorem 1.1(a) of the paper**: for `a` with `BaseCondition a`, every class satisfying (i), (ii), (iii) has the count. -/
theorem thm11a_gen (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hB : PW.BaseCondition a) (hPW : PW.PWConditions a r m) : CountForm a r m := by
  by_cases hev : Even (Nat.gcd r m)
  · have hIII : PW.CondIIIstar a r m := ((PW.theorem2 a ha).mpr hB) r m hm hev hPW
    exact count_of_target_gen h74 h78 h94 ha hm (Or.inr ⟨hev, hIII⟩)
  · exact count_of_target_gen h74 h78 h94 ha hm (Or.inl ⟨hev, hPW.1, hPW.2.1⟩)

end PW2a
