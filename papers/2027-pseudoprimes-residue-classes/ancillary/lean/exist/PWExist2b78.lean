/-
  Stage 2b of the existence chain (1 Jan 2027): PROOF of Lemma 7.8 of the paper (`PW.lemma78 : Lemma78`), both directions, from the
  variants of paper 242's `p246y_primes`, `p246y_class`, `p246y_verify` (`PWExist2b78Aux.lean`) and 242's accepted
  `p246y_lastprime` (`PWExist2b78Main.lean`).  The statement body below (from `namespace PW`) is repeated verbatim
  from `PWExist2bStatement78.lean`.
-/
import Mathlib
import PWExist2b78Main

namespace PW

/-- Carmichael's function `λ(n)` (the paper, Notation; the body of `carLam` of paper 242): the exponent of the
group `(ℤ/nℤ)^×`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-- The hypothesis (R★) of the paper, Lemma 7.8: "there are `k ≥ 2` and units `a₁, …, a_k` modulo `q` with `aᵢ ≡ 3 (mod 4)`,
`aᵢ ≢ 1` modulo every odd prime of `q`, `χ(aᵢ) = 1` and `a₁ ⋯ a_k ≡ α (mod q)`."  (`χ(a) = 1` is read for the residue class
of the integer `a` in `ZMod q`.) -/
def RStarChi (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → ℤ), 2 ≤ k ∧
    (∀ i, Int.gcd (u i) q = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u i ≡ 1 [ZMOD ℓ])) ∧ χ ((u i : ℤ) : ZMod q) = 1) ∧
    ∏ i, u i ≡ α [ZMOD q]

/-- The conclusion of the paper, Lemma 7.8, for one `P`: squarefree, odd, prime to `q`, at least two prime factors, all `≡ 3 (mod 4)`,
none dividing `G`, with `χ(r) = 1` for every prime `r ∣ P`; `λ(P)/2` odd and prime to `q` and to `G P`;
`α⁻¹ P = 1` in `ZMod q`; and `G P` a square modulo `λ(P)/2`. -/
def Lemma78Concl (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G P : ℕ) : Prop :=
  Squarefree P ∧ Odd P ∧ Nat.Coprime P q ∧ 2 ≤ P.primeFactors.card ∧
    (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ G ∧ χ ((p : ℕ) : ZMod q) = 1) ∧
    Odd (carmichaelLambda P / 2) ∧ Nat.Coprime (carmichaelLambda P / 2) q ∧
    Nat.Coprime (carmichaelLambda P / 2) (G * P) ∧
    (α : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((G * P : ℕ) : ZMod (carmichaelLambda P / 2)))

/-- The paper, Lemma 7.8 (both directions): "Let `q` be a positive integer with `4 ∣ q`, `χ` a real character modulo `q`, `α` a
reduced class modulo `q` and `G` a positive integer.  Suppose (R★).  Then there is a squarefree odd `P`, … [`Lemma78Concl`].
Conversely, the existence of such a `P` implies (R★)."  (`χ` real is `χ ^ 2 = 1`; the proof of the forward direction does
not use it.) -/
def Lemma78 : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ), 0 < q → 4 ∣ q → χ ^ 2 = 1 → Int.gcd α q = 1 → 0 < G →
    (RStarChi q χ α ↔ ∃ P : ℕ, Lemma78Concl q χ α G P)

/-! ### Controls -/

/-- The quadratic character `χ₋₄` modulo 4, as a Dirichlet character with values in `ℂ`. -/
noncomputable def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Positive control: (R★) holds for `q = 12`, the trivial character and `α = 1` (`k = 2`, `a₁ = a₂ = 11`). -/
def Control_RStarChi_12 : Prop := RStarChi 12 1 1

/-- Must-fail control, the character matters: (R★) fails for `q = 4`, `χ = χ₋₄` and every `α`, because the units `≡ 3 (mod 4)`
have `χ₋₄ = -1`. -/
def Control_not_RStarChi_chi4 : Prop := ∀ α : ℤ, ¬ RStarChi 4 chi4C α

/-- `chi4C` is a real character (`χ ^ 2 = 1`), so the hypothesis `χ ^ 2 = 1` of `Lemma78` is satisfiable with a
non-trivial `χ`. -/
def Control_chi4_real : Prop := chi4C ^ 2 = 1 ∧ chi4C ≠ 1

end PW


namespace PW

open LarsenShiftedCarmichael

lemma carmichaelLambda_eq (n : ℕ) : carmichaelLambda n = carLam n := rfl

private lemma carm_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ArithmeticFunction.carmichael p = p - 1 := by
  have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
  simpa [Nat.totient_prime hp] using this

/-- `λ(∏ T) = lcm (p - 1)` for a finite set `T` of odd primes (as in 242's `p246y_verify`). -/
private lemma carLam_eq (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    carLam (∏ p ∈ T, p) = T.lcm (fun p => p - 1) := by
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hT p hp).1.pos)
  haveI : NeZero (∏ p ∈ T, p) := ⟨hpos.ne'⟩
  unfold carLam
  rw [← ArithmeticFunction.carmichael_eq_exponent' (∏ p ∈ T, p)]
  rw [ArithmeticFunction.carmichael_finsetProd (s := T) (f := fun p => p)]
  · apply Finset.lcm_congr rfl
    intro p hp
    exact carm_prime p (hT p hp).1 (hT p hp).2
  · intro x hx y hy hxy
    exact (Nat.coprime_primes (hT x hx).1 (hT y hy).1).2 hxy

/-- Forward direction of Lemma 7.8. -/
theorem lemma78_fwd (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ) (hq : 0 < q) (h4q : 4 ∣ q)
    (hα : Int.gcd α q = 1) (hG : 0 < G) (h : RStarChi q χ α) : ∃ P : ℕ, Lemma78Concl q χ α G P := by
  obtain ⟨k, u, hk, hu, hprod⟩ := h
  obtain ⟨P, hsq, hodd, hcard, hp, hL1, hL2, hL3, hinv, hsqr⟩ :=
    PW.Two.main78 q χ α G hq h4q hα hG k hk u (fun i => ⟨(hu i).1, (hu i).2.1, (hu i).2.2.1⟩)
      (fun i => (hu i).2.2.2) hprod
  refine ⟨P, hsq, hodd, ?_, hcard, hp, hL1, hL2, hL3, hinv, hsqr⟩
  -- `P` is prime to `q`, since `α⁻¹ P = 1` and `α` is a unit
  have hunit : IsUnit ((P : ℕ) : ZMod q) :=
    isUnit_iff_exists_inv.2 ⟨(α : ZMod q)⁻¹, by rw [mul_comm]; exact hinv⟩
  exact (ZMod.isUnit_iff_coprime P q).1 hunit

/-- Converse direction of Lemma 7.8. -/
theorem lemma78_conv (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ) (hq : 0 < q)
    (hα : Int.gcd α q = 1) (P : ℕ) (h : Lemma78Concl q χ α G P) : RStarChi q χ α := by
  obtain ⟨hsq, hodd, hPq, hcard, hp, hL1, hL2, hL3, hinv, hsqr⟩ := h
  haveI : NeZero q := ⟨hq.ne'⟩
  have hP0 : 0 < P := hodd.pos
  set s := P.primeFactors with hs
  -- `(P : ZMod q) = α`
  have hαu : IsUnit (α : ZMod q) := by
    have hc : IsCoprime α (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hα
    obtain ⟨u, w, huw⟩ := hc
    refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q), ?_⟩
    have h1 : ((u * α + w * q : ℤ) : ZMod q) = 1 := by rw [huw]; simp
    push_cast at h1
    rw [ZMod.natCast_self, mul_zero, add_zero] at h1
    rw [mul_comm]; exact h1
  have hPα : (P : ZMod q) = (α : ZMod q) := by
    have := congrArg (fun x => (α : ZMod q) * x) hinv
    simp only [mul_one] at this
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hαu, one_mul] at this
    exact this
  have hPαint : (P : ℤ) ≡ α [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ _).1 (by simpa using hPα)
  -- the units: the prime factors of `P`
  let e : Fin s.card ≃ {x // x ∈ s} := s.equivFin.symm
  refine ⟨s.card, fun i => (((e i : {x // x ∈ s}) : ℕ) : ℤ), hcard, fun i => ?_, ?_⟩
  · have hr := (e i).2
    have hrp : ((e i : {x // x ∈ s}) : ℕ).Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : ((e i : {x // x ∈ s}) : ℕ) ∣ P := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨h4, hnG, hχ⟩ := hp _ hr
    refine ⟨?_, ?_, ?_, by simpa using hχ⟩
    · rw [Int.gcd_natCast_natCast]
      exact Nat.Coprime.coprime_dvd_left hrd hPq
    · have : (((e i : {x // x ∈ s}) : ℕ) : ℤ) % 4 = 3 := by exact_mod_cast h4
      exact this
    · intro ℓ hℓ hℓ2 hℓq hmod
      -- `(r - 1)/2` divides `λ(P)/2`, which is prime to `q`
      have hrP : ∀ r ∈ s, r.Prime ∧ r ≠ 2 := fun r hr' =>
        ⟨Nat.prime_of_mem_primeFactors hr', by have := (hp r hr').1; omega⟩
      have hPeq : P = ∏ r ∈ s, r := (Nat.prod_primeFactors_of_squarefree hsq).symm
      have hlam : carmichaelLambda P = s.lcm (fun r => r - 1) := by
        rw [carmichaelLambda_eq]
        conv_lhs => rw [hPeq]
        exact carLam_eq s hrP
      have hr1 : ((e i : {x // x ∈ s}) : ℕ) - 1 ∣ carmichaelLambda P := by
        rw [hlam]; exact Finset.dvd_lcm (f := fun r => r - 1) hr
      have hr4 := (hp _ hr).1
      obtain ⟨t, ht⟩ := hr1
      have hev : 2 ∣ carmichaelLambda P := by
        rw [ht]; exact Dvd.dvd.mul_right (by omega) t
      have hdiv : ((e i : {x // x ∈ s}) : ℕ) - 1 = 2 * ((((e i : {x // x ∈ s}) : ℕ) - 1) / 2) := by omega
      have hdvd2 : (((e i : {x // x ∈ s}) : ℕ) - 1) / 2 ∣ carmichaelLambda P / 2 := by
        refine ⟨t, ?_⟩
        rw [ht]
        generalize ((e i : {x // x ∈ s}) : ℕ) - 1 = m at hdiv ⊢
        obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, hdiv⟩
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      -- `ℓ ∣ r - 1` from `r ≡ 1 (mod ℓ)`
      have hℓd : ℓ ∣ ((e i : {x // x ∈ s}) : ℕ) - 1 := by
        have hm : (1 : ℤ) ≡ (((e i : {x // x ∈ s}) : ℕ) : ℤ) [ZMOD ℓ] := hmod.symm
        have := Int.modEq_iff_dvd.1 hm
        have h' : ((ℓ : ℕ) : ℤ) ∣ ((((e i : {x // x ∈ s}) : ℕ) - 1 : ℕ) : ℤ) := by
          have hr1' : 1 ≤ ((e i : {x // x ∈ s}) : ℕ) := hrp.one_lt.le
          push_cast [Nat.cast_sub hr1']
          exact this
        exact_mod_cast h'
      have hℓ2' : ℓ ∣ 2 * ((((e i : {x // x ∈ s}) : ℕ) - 1) / 2) := by rw [← hdiv]; exact hℓd
      have hℓhalf : ℓ ∣ (((e i : {x // x ∈ s}) : ℕ) - 1) / 2 := by
        rcases (Nat.Prime.dvd_mul hℓ).1 hℓ2' with h2 | h2
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h2) hℓ2
        · exact h2
      have hℓL : ℓ ∣ carmichaelLambda P / 2 := hℓhalf.trans hdvd2
      exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hL2 hℓL hℓq)
  · -- the product
    have h1 : (∏ i : Fin s.card, (((e i : {x // x ∈ s}) : ℕ) : ℤ)) = ∏ x : {x // x ∈ s}, (((x : {x // x ∈ s}) : ℕ) : ℤ) :=
      Equiv.prod_comp e (fun x : {x // x ∈ s} => (((x : {x // x ∈ s}) : ℕ) : ℤ))
    have h2 : (∏ x : {x // x ∈ s}, (((x : {x // x ∈ s}) : ℕ) : ℤ)) = ∏ x ∈ s, ((x : ℕ) : ℤ) :=
      Finset.prod_coe_sort s (fun x : ℕ => (x : ℤ))
    have h3 : (∏ x ∈ s, ((x : ℕ) : ℤ)) = (P : ℤ) := by
      have := Nat.prod_primeFactors_of_squarefree hsq
      rw [← Nat.cast_prod, hs, this]
    rw [h1, h2, h3]
    exact hPαint

/-- **Lemma 7.8 of the paper** (both directions). -/
theorem lemma78 : Lemma78 := by
  intro q χ α G hq h4q _ hα hG
  exact ⟨fun h => lemma78_fwd q χ α G hq h4q hα hG h, fun ⟨P, hP⟩ => lemma78_conv q χ α G hq hα P hP⟩

/-! ### The controls -/

theorem control_RStarChi_12 : Control_RStarChi_12 := by
  unfold Control_RStarChi_12 RStarChi
  have u11 : IsUnit (11 : ZMod 12) := isUnit_iff_exists_inv.2 ⟨11, by decide⟩
  refine ⟨2, fun _ => 11, le_rfl, fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show Int.gcd 11 12 = 1
    decide
  · show (11 : ℤ) ≡ 3 [ZMOD 4]
    decide
  · intro ℓ hℓ hℓ2 hℓq
    have h3 : ℓ ∣ 3 := by
      have h12 : ℓ ∣ 12 := hℓq
      have : ℓ ∣ 2 ^ 2 * 3 := by simpa using h12
      rcases (Nat.Prime.dvd_mul hℓ).1 this with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow h)) hℓ2
      · exact h
    have : ℓ = 3 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).1 h3
    subst this
    show ¬ ((11 : ℤ) ≡ 1 [ZMOD ((3 : ℕ) : ℤ)])
    decide
  · show (1 : DirichletCharacter ℂ 12) (((11 : ℤ)) : ZMod 12) = 1
    have : ((11 : ℤ) : ZMod 12) = 11 := by norm_num
    rw [this, MulChar.one_apply u11]
  · show ((11 : ℤ) * 11 : ℤ) ≡ 1 [ZMOD 12]
    decide

theorem control_chi4_real : Control_chi4_real := by
  have h1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  have u1 : IsUnit (1 : ZMod 4) := isUnit_one
  have u3 : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.2 ⟨3, by decide⟩
  unfold Control_chi4_real
  refine ⟨?_, ?_⟩
  · apply MulChar.ext'
    intro a
    fin_cases a
    · have n0 : ¬ IsUnit (0 : ZMod 4) := by
        intro h
        have := (ZMod.isUnit_iff_coprime 0 4).1 (by simpa using h)
        revert this; decide
      show (chi4C ^ 2) 0 = (1 : DirichletCharacter ℂ 4) 0
      rw [pow_two, MulChar.mul_apply, MulChar.map_nonunit chi4C n0,
        MulChar.map_nonunit (1 : DirichletCharacter ℂ 4) n0, zero_mul]
    · show (chi4C ^ 2) 1 = (1 : DirichletCharacter ℂ 4) 1
      rw [pow_two, MulChar.mul_apply, MulChar.one_apply u1]
      simp [chi4C, MulChar.ringHomComp_apply, h1]
    · have n2 : ¬ IsUnit (2 : ZMod 4) := by
        intro h
        have := (ZMod.isUnit_iff_coprime 2 4).1 (by simpa using h)
        revert this; decide
      show (chi4C ^ 2) 2 = (1 : DirichletCharacter ℂ 4) 2
      rw [pow_two, MulChar.mul_apply, MulChar.map_nonunit chi4C n2,
        MulChar.map_nonunit (1 : DirichletCharacter ℂ 4) n2, zero_mul]
    · show (chi4C ^ 2) 3 = (1 : DirichletCharacter ℂ 4) 3
      rw [pow_two, MulChar.mul_apply, MulChar.one_apply u3]
      simp [chi4C, MulChar.ringHomComp_apply, h3]
  · intro h
    have := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
    simp only [chi4C] at this
    rw [MulChar.one_apply u3] at this
    simp [MulChar.ringHomComp_apply, h3] at this
    norm_num at this

theorem control_not_RStarChi_chi4 : Control_not_RStarChi_chi4 := by
  intro α
  rintro ⟨k, u, hk, hu, -⟩
  obtain ⟨-, h4, -, hχ⟩ := hu ⟨0, by omega⟩
  have h3 : (u ⟨0, by omega⟩) % 4 = 3 := h4
  have := ZMod.χ₄_int_three_mod_four h3
  unfold chi4C at hχ
  simp [MulChar.ringHomComp_apply, this] at hχ
  exact absurd hχ (by norm_num)

end PW

#print axioms PW.lemma78
#print axioms PW.lemma78_fwd
#print axioms PW.lemma78_conv
#print axioms PW.control_RStarChi_12
#print axioms PW.control_not_RStarChi_chi4
#print axioms PW.control_chi4_real
