
/-! ## Stage 4: the proofs (fidelity review, C4, C5 and the vacuity control)

The statements above are in namespace `PW4`; they are copies, with the same text, of definitions in `PW3` (stage 3), `PW2a` and `PW`.
The identifications are by unfolding (`exact`), as in the headline theorems of stage 3.  The inputs are the stage-3 headlines
(`PW3.stableFormCovered`, `PW3.corollary_base2`), Theorem A of the notes on the stable form (`PWS.theoremA`, which gives item (c) of Theorem 1.2), and PW's
Lemma 4.1 in the form `PW2a.necessity` ((i) for every class that contains a pseudoprime). -/

namespace PW4

/-- The `PW4` copies are the `PW3` constants (checked by the kernel, not only by reading). -/
example : @coprimePart = @PW3.coprimePart := rfl
example : @ell = @PW3.ell := rfl
example : @IsPseudoprime = @PW3.IsPseudoprime := rfl
example : @CondH = @PW3.CondH := rfl
example : @CondG = @PW3.CondG := rfl
example : @CondJacobi = @PW3.CondJacobi := rfl
example : @PWConditions = @PW3.PWConditions := rfl
example : @CondIIIstar = @PW3.CondIIIstar := rfl
example : @OddCovered = @PW3.OddCovered := rfl
example : @R1Good = @PW3.R1Good := rfl
example : @EvenCovered = @PW3.EvenCovered := rfl
example : @CountForm = @PW3.CountForm := rfl

/-- **Theorem 1.2 of the paper, all four items, for the `OddCovered` and `EvenCovered` bases** (C4 of the fidelity review).  Items (a), (b), (d) and the
middle term `Target` are the stage-3 headline `PW3.stableFormCovered`; item (c) is `PWS.theoremA` (of `PWStable.lean`)
((b) ↔ (c) ↔ `Target`, every base `a ≥ 2`). -/
theorem theorem12Covered : Theorem12Covered := by
  intro a r m ha hm hodd hev
  obtain ⟨h1, h2, h3⟩ := PW3.stableFormCovered a r m ha hm hodd hev
  obtain ⟨hA1, hA2⟩ := PWS.theoremA a r m ha hm
  exact ⟨h1, hA1, hA2.trans h3⟩

/-- **Corollary 1.9 of the paper, items (a), (b), (c), for the `OddCovered` and `EvenCovered` bases, with (b) as printed** ("(i) and (ii) hold
if `g` is odd, and (i) and (iii★) hold if `g` is even"; C4 of the fidelity review).  From `PW3.stableFormCovered` and `PW2a.necessity`. -/
theorem corollary19Covered : Corollary19Covered := by
  intro a r m ha hm hodd hev
  obtain ⟨h1, h2, h3⟩ := PW3.stableFormCovered a r m ha hm hodd hev
  have hex : (∃ n : ℕ, n ≡ r [MOD m] ∧ PW3.IsPseudoprime a n) ↔ PW3.Target a r m := h1.trans h2
  have key : PW3.Target a r m ↔
      ((¬ Even (Nat.gcd r m) → PW3.CondH a r m ∧ PW3.CondG a r m) ∧
        (Even (Nat.gcd r m) → PW3.CondH a r m ∧ PW3.CondIIIstar a r m)) := by
    constructor
    · intro ht
      obtain ⟨n, hn, hps⟩ := hex.mpr ht
      have hH : PW3.CondH a r m := (PW2a.necessity ha hm hn hps).1
      rcases ht with ⟨hg, hH', hG⟩ | ⟨hg, hIII⟩
      · exact ⟨fun _ => ⟨hH', hG⟩, fun he => absurd he hg⟩
      · exact ⟨fun h => absurd hg h, fun _ => ⟨hH, hIII⟩⟩
    · rintro ⟨hodd', heven'⟩
      by_cases hg : Even (Nat.gcd r m)
      · exact Or.inr ⟨hg, (heven' hg).2⟩
      · exact Or.inl ⟨hg, (hodd' hg).1, (hodd' hg).2⟩
  exact ⟨hex.trans key, key.symm.trans h3⟩

/-- `PWConditions 2 0 2`: the class of the even numbers satisfies (i)-(iii) for the base 2. -/
theorem pwConditions_2_0_2 : PW3.PWConditions 2 0 2 := by
  refine ⟨PW3.control_hyp_18.2.2.1, ?_, ?_⟩
  · unfold PW3.CondG
    rw [show Nat.gcd 0 2 = 2 by norm_num, PW3.cp_2_2]
  · intro _
    refine ⟨2, by norm_num, by decide, ?_⟩
    rw [show PW3.coprimePart (2 * 2) 2 = 1 by decide +kernel]
    exact jacobiSym.one_right _

/-- **The clause of Corollary 1.9 on even base-2 pseudoprimes** (C5 of the fidelity review): `PW3.corollary_base2` in the class `0 mod 2`
(`PWConditions 2 0 2`), since `Even n ↔ n ≡ 0 (mod 2)`. -/
theorem evenBase2Count : EvenBase2Count := by
  intro ε hε
  obtain ⟨x₀, hx⟩ := PW3.corollary_base2.2 0 2 (by norm_num) pwConditions_2_0_2 ε hε
  refine ⟨x₀, fun x hx' => ?_⟩
  have hs : {n : ℕ | (n : ℝ) ≤ x ∧ Even n ∧ IsPseudoprime 2 n} =
      {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ 0 [MOD 2] ∧ PW3.IsPseudoprime 2 n} := by
    ext n
    simp only [Set.mem_setOf_eq, Nat.modEq_zero_iff_dvd, even_iff_two_dvd]
    rfl
  rw [hs]
  exact hx x hx'

/-- **Vacuity control (must fail), proved directly and not through the headlines:** `CountForm 2 0 4` is false.  No base-`2` pseudoprime is
`≡ 0 (mod 4)`: `4 ∣ n` and `2^n ≡ 2 (mod n)` give `2^n ≡ 2 (mod 4)`, while `4 ∣ 2^n` for `n ≥ 2`; so the set counted is empty. -/
theorem control_not_countForm : Control_not_countForm := by
  intro h
  obtain ⟨x₀, hx⟩ := h (1 / 216) (by norm_num)
  have hx' := hx (max x₀ 1) (le_max_left _ _)
  have hempty : {n : ℕ | (n : ℝ) ≤ max x₀ 1 ∧ n ≡ 0 [MOD 4] ∧ IsPseudoprime 2 n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h4 hps
    obtain ⟨h1, -, hpow⟩ := hps
    have h4n : 4 ∣ n := Nat.modEq_zero_iff_dvd.mp h4
    have hmod : 2 ^ n ≡ 2 [MOD 4] := Nat.ModEq.of_dvd h4n hpow
    have hdvd : 4 ∣ 2 ^ n := by
      have : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 h1
      simpa using this
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at hmod
    unfold Nat.ModEq at hmod
    omega
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at hx'
  have hnn : (0 : ℝ) ≤ (max x₀ 1) ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  exact absurd hx' (not_lt.mpr hnn)

/-- `OddCovered 2` (`2 = 2^1`, `2 % 12 ≠ 0`); with `EvenCovered 2` of stage 3 the hypotheses of `Theorem12Covered` and `Corollary19Covered` hold at `a = 2`. -/
theorem oddCovered_2 : OddCovered 2 := ⟨2, 1, le_refl _, one_pos, by norm_num, by decide⟩

/-- Positive partner of the control: `CountForm 2 1 2` holds (the class of the odd numbers contains 341 = 11·31 and satisfies `Target`), from
`PW3.stableFormCovered` at `a = 2`. -/
theorem countForm_2_1_2 : CountForm 2 1 2 :=
  ((PW3.stableFormCovered 2 1 2 (le_refl _) (by norm_num) oddCovered_2
    PW3.control_EvenCovered_true.1).2.2).mp PW3.control_target.1

/-- The hypotheses of `Theorem12Covered` and `Corollary19Covered` are satisfiable: `a = 2` is `OddCovered` and `EvenCovered`. -/
theorem control_hyp_12 : OddCovered 2 ∧ EvenCovered 2 := ⟨oddCovered_2, PW3.control_EvenCovered_true.1⟩

end PW4

#print axioms PW4.theorem12Covered
#print axioms PW4.corollary19Covered
#print axioms PW4.evenBase2Count
#print axioms PW4.control_not_countForm
#print axioms PW4.countForm_2_1_2
#print axioms PW4.control_hyp_12
