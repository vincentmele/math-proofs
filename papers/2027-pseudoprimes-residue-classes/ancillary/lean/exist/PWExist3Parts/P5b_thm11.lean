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
import P5a_thm18

namespace PW2a

/-! ### Theorem 1.1(a) of the paper and the stable form, for the covered bases -/

/-- The count form of the existence of pseudoprimes in a class. -/
def CountForm (a r m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
    ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-- Necessity of (i) and (ii) for every class that contains a pseudoprime (Pomerance and Wagstaff, Lemma 4.1; the case of `g` odd). -/
lemma necessity {a r m n : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hnr : n ≡ r [MOD m]) (hn : IsPseudoprime a n) :
    PW.CondH a r m ∧ PW.CondG a r m := by
  obtain ⟨hn1, -, hpow⟩ := hn
  have hn1' : 1 ≤ n := hn1.le
  have ha0 : a ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd r m := ⟨_, rfl⟩
  have hgn : Nat.gcd n m = g := by rw [hg]; exact hnr.gcd_eq
  have hgn_dvd : g ∣ n := by rw [← hgn]; exact Nat.gcd_dvd_left n m
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right r hm
  refine ⟨?_, ?_⟩
  · unfold PW.CondH
    rw [← hg]
    have hd : PW.coprimePart a g ∣ n := (PW.cp_dvd_self (a := a) hgpos.ne').1.trans hgn_dvd
    have hc : Nat.Coprime a (PW.coprimePart a g) := (PW.cp_dvd_self (a := a) hgpos.ne').2.symm
    have h1 : PW.ell a (PW.coprimePart a g) ∣ n - 1 := PW.ell_dvd_pred hpow hd hc hn1'
    have h2 : Nat.gcd (PW.ell a (PW.coprimePart a g)) m ∣ n - 1 := (Nat.gcd_dvd_left _ _).trans h1
    have h3 : ((Nat.gcd (PW.ell a (PW.coprimePart a g)) m : ℕ) : ℤ) ∣ (n : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.mpr h2
      rwa [Nat.cast_sub hn1', Nat.cast_one] at this
    have h4 : ((Nat.gcd (PW.ell a (PW.coprimePart a g)) m : ℕ) : ℤ) ∣ (r : ℤ) - (n : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans ((Nat.modEq_iff_dvd).mp hnr)
    have := dvd_add h4 h3
    simpa using this
  · unfold PW.CondG
    rw [← hg]
    refine (PW.condG_iff hgpos.ne' ha0).mpr (fun p hp hpa => ?_)
    have h1 : g.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hgpos.ne' (by omega)).mpr hgn_dvd p
    exact h1.trans (PW.val_le hp hpa ha0 hpow (by omega))

/-- A class that contains a base-`a` pseudoprime satisfies `Target` (Lemma 4.1 of PW for `g` odd, Lemma N for `g` even). -/
lemma target_of_exists {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (h : ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) : PW.Target a r m := by
  obtain ⟨n, hnr, hn⟩ := h
  by_cases hev : Even (Nat.gcd r m)
  · obtain ⟨-, hIII⟩ := PW.lemmaN a r m ha hm hev ⟨n, hnr, hn⟩
    exact Or.inr ⟨hev, hIII⟩
  · obtain ⟨hH, hG⟩ := necessity ha hm hnr hn
    exact Or.inl ⟨hev, hH, hG⟩

/-- `Target` gives the count form, for `OddCovered` and `EvenCovered` bases. -/
lemma count_of_target (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : OddCovered a) (hev : EvenCovered a) (hT : PW.Target a r m) : CountForm a r m := by
  intro ε hε
  rcases hT with ⟨hne, hH, hG⟩ | ⟨hev', hIII⟩
  · obtain ⟨x₀, hx₀⟩ := theorem17Covered' h74 h78 h94 a r m ha hm hodd hne hH hG ε hε
    refine ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) ?_⟩
    have hfin : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.Finite :=
      (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
    have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} ⊆
        {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n} :=
      fun n hn => ⟨hn.1, hn.2.1, hn.2.2.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  · exact thm18_noH h74 h78 h94 ha hm hev hev' hIII ε hε

lemma exists_of_count {a r m : ℕ} (h : CountForm a r m) : ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n :=
  nonempty_of_count (P := fun n => n ≡ r [MOD m] ∧ IsPseudoprime a n) h

lemma oddCovered_of_r1Good {a : ℕ} (h : R1Good a) : OddCovered a := by
  obtain ⟨b, e, hb, he, hbe, hcase⟩ := h
  refine ⟨b, e, hb, he, hbe, ?_⟩
  rcases hcase with ⟨h0, -⟩ | ⟨-, h0, -⟩ <;> exact h0

/-- A base with `BaseCondition` is not of the form `5 c²` or `15 c²`. -/
lemma evenCovered_of_base {a : ℕ} (ha : 2 ≤ a) (hB : PW.BaseCondition a) (hR : R1Good a) : EvenCovered a := by
  refine Or.inr ⟨hR, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h := PW.sqfPart_eq_of PW.sf_five hc (by omega)
    obtain ⟨h1, -⟩ := hB
    rw [h] at h1
    rcases h1 with h1 | h1 | ⟨-, h1⟩ <;> omega
  · rintro ⟨c, hc⟩
    have h := PW.sqfPart_eq_of PW.sf_fifteen hc (by omega)
    obtain ⟨h1, -⟩ := hB
    rw [h] at h1
    rcases h1 with h1 | h1 | ⟨h2, -⟩
    · omega
    · omega
    · exact absurd h2 (by decide)

/-- **Theorem 1.1(a) of the paper for the covered bases**: for `a` with `BaseCondition a` and `R1Good a`, every class `r mod m` that satisfies
(i), (ii), (iii) contains more than `x^{1/108-ε}` base-`a` pseudoprimes up to `x`, for every `ε > 0` and all large `x`. -/
theorem thm11a_count (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hB : PW.BaseCondition a) (hR : R1Good a) (hPW : PW.PWConditions a r m) : CountForm a r m := by
  intro ε hε
  have hcov : EvenCovered a := evenCovered_of_base ha hB hR
  by_cases hev : Even (Nat.gcd r m)
  · have hIII : PW.CondIIIstar a r m := ((PW.theorem2 a ha).mpr hB) r m hm hev hPW
    exact count_of_target h74 h78 h94 ha hm (oddCovered_of_r1Good hR) hcov (Or.inr ⟨hev, hIII⟩) ε hε
  · exact count_of_target h74 h78 h94 ha hm (oddCovered_of_r1Good hR) hcov (Or.inl ⟨hev, hPW.1, hPW.2.1⟩) ε hε

/-- The printed conjecture of Pomerance and Wagstaff for the bases of Theorem 1.1(a) with `R1Good`. -/
theorem thm11a_infinite (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a : ℕ} (ha : 2 ≤ a)
    (hB : PW.BaseCondition a) (hR : R1Good a) : PW.PWConjectureAt a := by
  intro r m hm hPW
  exact infinite_of_count (P := fun n => n ≡ r [MOD m] ∧ IsPseudoprime a n)
    (thm11a_count h74 h78 h94 ha hm hB hR hPW)

/-- The stable form, for `OddCovered` and `EvenCovered` bases. -/
theorem stable_form (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : OddCovered a) (hev : EvenCovered a) :
    ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔ PW.StablePW a r m) ∧
      (PW.StablePW a r m ↔ PW.Target a r m) ∧ (PW.Target a r m ↔ CountForm a r m) := by
  have hA := PWS.theoremA a r m ha hm
  have h12 : PW.StablePW a r m ↔ PW.Target a r m := hA.1.trans hA.2
  have h23 : PW.Target a r m ↔ CountForm a r m :=
    ⟨count_of_target h74 h78 h94 ha hm hodd hev,
      fun h => target_of_exists ha hm (exists_of_count h)⟩
  refine ⟨?_, h12, h23⟩
  exact ⟨fun h => h12.mpr (target_of_exists ha hm h), fun h => exists_of_count (h23.mp (h12.mp h))⟩

end PW2a
