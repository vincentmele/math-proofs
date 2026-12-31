/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_5_1_residue`, Prove2Me theorem 83913df0-275e-5e0d-adab-2baca4bd39c4
  https://prove2.me/theorems/83913df0-275e-5e0d-adab-2baca4bd39c4
Submission cccd1c4f-5275-4bc8-9df7-63f91b448ee8 by vincentmele,
  submitted 2026-12-28 01:17 UTC, accepted 2026-12-28 01:18 UTC.
Statement by vincentmele, published 2026-12-26 22:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_1_residue`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P246a

open LarsenShiftedCarmichael

/-- Splitting `M` into two coprime parts, the primes of the first satisfying `Q`, those of the second not. -/
private theorem split_coprime (M : ℕ) (hM : M ≠ 0) (Q : ℕ → Prop) :
    ∃ M₁ M₂ : ℕ, M₁ * M₂ = M ∧ Nat.Coprime M₁ M₂ ∧ (∀ ℓ, ℓ.Prime → ℓ ∣ M₁ → Q ℓ) ∧
      (∀ ℓ, ℓ.Prime → ℓ ∣ M₂ → ¬ Q ℓ) := by
  classical
  refine ⟨∏ p ∈ M.primeFactors with Q p, p ^ M.factorization p,
    ∏ p ∈ M.primeFactors with ¬ Q p, p ^ M.factorization p, ?_, ?_, ?_, ?_⟩
  · rw [Finset.prod_filter_mul_prod_filter_not M.primeFactors Q (fun p => p ^ M.factorization p)]
    have := Nat.prod_factorization_pow_eq_self hM
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  · refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp hq
    have hne : p ≠ q := fun h => hq.2 (h ▸ hp.2)
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp.1.1 hq.1.1).2 hne)
  · intro ℓ hℓ hdvd
    obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finset_prod_iff hℓ.prime _).1 hdvd
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have := (Nat.prime_dvd_prime_iff_eq hℓ hp.1.1).1 (hℓ.dvd_of_dvd_pow hpd)
    rw [this]; exact hp.2
  · intro ℓ hℓ hdvd
    obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finset_prod_iff hℓ.prime _).1 hdvd
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have := (Nat.prime_dvd_prime_iff_eq hℓ hp.1.1).1 (hℓ.dvd_of_dvd_pow hpd)
    rw [this]; exact hp.2

/-- Chinese remainder theorem for integers. -/
private theorem crt2 (m n : ℕ) (h : Nat.Coprime m n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨x * (v * n) + y * (u * m), ?_, ?_⟩
  · apply (Int.modEq_iff_dvd).2
    exact ⟨u * (x - y), by linear_combination (-x) * huv⟩
  · apply (Int.modEq_iff_dvd).2
    exact ⟨v * (y - x), by linear_combination (-y) * huv⟩

private theorem lcm2_mod4 (x y : ℕ) (hx : x % 4 = 2) (hy : y % 4 = 2) : Nat.lcm x y % 4 = 2 := by
  obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
  rw [Nat.lcm_mul_left]
  have hx' : Odd x' := by rw [Nat.odd_iff]; omega
  have hy' : Odd y' := by rw [Nat.odd_iff]; omega
  have hl : Odd (Nat.lcm x' y') :=
    Odd.of_dvd_nat (hx'.mul hy') (Nat.lcm_dvd (Dvd.intro _ rfl) (Dvd.intro_left _ rfl))
  rw [Nat.odd_iff] at hl
  omega

private theorem lcm_finset_mod4 (f : ℕ → ℕ) (S : Finset ℕ) (hf : ∀ r ∈ S, f r % 4 = 2) :
    S.lcm f = 1 ∨ S.lcm f % 4 = 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => left; simp
  | insert r S hr ih =>
    rw [Finset.lcm_insert]
    change Nat.lcm (f r) (S.lcm f) = 1 ∨ Nat.lcm (f r) (S.lcm f) % 4 = 2
    have h1 : f r % 4 = 2 := hf r (Finset.mem_insert_self _ _)
    rcases ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)) with h | h
    · right
      rw [h, Nat.lcm_one_right]; exact h1
    · right
      exact lcm2_mod4 _ _ h1 h

private theorem multModulus_odd (a : ℤ) (ha : a = 1 ∨ a = -1) (P : ℕ) (hP0 : 0 < P)
    (hr : ∀ r ∈ P.primeFactors, (r : ℤ) ≡ a + 2 [ZMOD 4]) : Odd (multModulus a P) := by
  by_cases h1 : P = 1
  · subst h1; simp [multModulus, lambdaA]
  · have hS : P.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
    obtain ⟨r0, hr0⟩ := hS
    have hf : ∀ r ∈ P.primeFactors, (fun r : ℕ => ((r : ℤ) - a).natAbs) r % 4 = 2 := by
      intro r hrm
      have := hr r hrm
      unfold Int.ModEq at this
      simp only
      omega
    have := lcm_finset_mod4 _ P.primeFactors hf
    simp only [multModulus, lambdaA, h1, if_false]
    rcases this with h | h
    · -- lcm = 1 is impossible: it is divisible by `f r0 ≥ 2`
      exfalso
      have hd : ((r0 : ℤ) - a).natAbs ∣ P.primeFactors.lcm (fun r : ℕ => ((r : ℤ) - a).natAbs) :=
        Finset.dvd_lcm hr0
      rw [h] at hd
      have := hf r0 hr0
      have := Nat.eq_one_of_dvd_one hd
      simp only at *
      omega
    · rw [Nat.odd_iff]; omega

private theorem solution_aux (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : AdmissibleMultiplier a b P) :
    ∃ a₀ : ℤ,
      (a₀ : ZMod (multModulus a P)) ^ 2 =
          (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹ ∧
        a₀ ≡ a + 2 [ZMOD 4] ∧ Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2 ∧
        Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) % 4 = 2 := by
  obtain ⟨hP0, hsq, hPodd, hcond, hgcd, hord, hE⟩ := hP
  have hModd : Odd (multModulus a P) :=
    multModulus_odd a ha P hP0 (fun r hr => (hcond r hr).2)
  obtain ⟨M, hMdef⟩ : ∃ M, multModulus a P = M := ⟨_, rfl⟩
  rw [hMdef] at hModd hord ⊢
  have hM0 : M ≠ 0 := by rintro rfl; exact absurd hModd (by decide)
  haveI : NeZero M := ⟨hM0⟩
  obtain ⟨k, hk⟩ := hord
  set u : ZMod M := (b : ZMod M) * ((P : ZMod M))⁻¹ with hu
  set o := orderOf u with ho
  have huo : u ^ o = 1 := pow_orderOf_eq_one u
  have hodd : Odd o := ⟨k, hk⟩
  -- the square root `w` of `u`
  set w : ZMod M := u ^ ((o + 1) / 2) with hw
  have hw2 : w ^ 2 = u := by
    rw [hw, ← pow_mul]
    have : (o + 1) / 2 * 2 = o + 1 := by omega
    rw [this, pow_succ, huo, one_mul]
  obtain ⟨W, hW⟩ : ∃ W : ℤ, (W : ZMod M) = w := ZMod.intCast_surjective w
  -- split `M`
  obtain ⟨M₁, M₂, hM12, hcop, hQ1, hQ2⟩ :=
    split_coprime M hM0 (fun ℓ => (ℓ : ℤ) ∣ W - a)
  have hM4 : Nat.Coprime M 4 := by
    have : Nat.Coprime M (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hModd)
    simpa using this
  obtain ⟨z, hz1, hz2⟩ := crt2 M₁ M₂ hcop (-W) W
  obtain ⟨a₀, ha1, ha2⟩ := crt2 M 4 hM4 z (a + 2)
  have hM1dvd : (M₁ : ℤ) ∣ M := ⟨M₂, by rw [← hM12]; push_cast; ring⟩
  have hM2dvd : (M₂ : ℤ) ∣ M := ⟨M₁, by rw [← hM12]; push_cast; ring⟩
  have h1 : a₀ ≡ -W [ZMOD M₁] := (ha1.of_dvd hM1dvd).trans hz1
  have h2 : a₀ ≡ W [ZMOD M₂] := (ha1.of_dvd hM2dvd).trans hz2
  have ha4 : a₀ ≡ a + 2 [ZMOD 4] := by simpa using ha2
  -- (1) the square
  have hsqM : a₀ ^ 2 ≡ W ^ 2 [ZMOD M] := by
    have e1 : a₀ ^ 2 ≡ W ^ 2 [ZMOD M₁] := by
      have := h1.pow 2; simpa [neg_sq] using this
    have e2 : a₀ ^ 2 ≡ W ^ 2 [ZMOD M₂] := h2.pow 2
    have := (Int.modEq_and_modEq_iff_modEq_mul (m := (M₁ : ℤ)) (n := (M₂ : ℤ))
      (by simpa using hcop)).1 ⟨e1, e2⟩
    rw [← Nat.cast_mul, hM12] at this
    exact this
  have hsq' : (a₀ : ZMod M) ^ 2 = u := by
    have := (ZMod.intCast_eq_intCast_iff _ _ M).2 hsqM
    push_cast at this
    rw [this, hW, hw2]
  -- (3) the gcd
  have hd4 : (a₀ - a) % 4 = 2 := by
    unfold Int.ModEq at ha4
    omega
  obtain ⟨d, hd⟩ : ∃ d : ℤ, a₀ - a = 2 * d := ⟨(a₀ - a) / 2, by omega⟩
  have hdodd : Odd d := ⟨(d - 1) / 2, by omega⟩
  have hcop2 : IsCoprime d 2 := by
    obtain ⟨j, hj⟩ := hdodd
    exact ⟨1, -j, by rw [hj]; ring⟩
  have hcopM : Nat.Coprime d.natAbs M := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓd hℓM
    have hℓdz : (ℓ : ℤ) ∣ d := Int.natCast_dvd.2 hℓd
    have hℓdz' : (ℓ : ℤ) ∣ a₀ - a := by rw [hd]; exact dvd_mul_of_dvd_right hℓdz 2
    have hℓodd : ℓ ≠ 2 := by
      rintro rfl
      exact absurd (Odd.of_dvd_nat hModd hℓM) (by decide)
    rw [← hM12] at hℓM
    rcases (Nat.Prime.dvd_mul hℓ).1 hℓM with h | h
    · -- ℓ ∣ M₁
      have hQ := hQ1 ℓ hℓ h
      have hl1 : (ℓ : ℤ) ∣ a₀ + W := by
        have := (Int.modEq_iff_dvd.1 h1.symm)
        have h3 : (ℓ : ℤ) ∣ (M₁ : ℤ) := Int.natCast_dvd_natCast.2 h
        have := dvd_trans h3 this
        simpa [sub_neg_eq_add, add_comm] using this
      have : (ℓ : ℤ) ∣ 2 * a := by
        have e : 2 * a = (a₀ + W) - (a₀ - a) - (W - a) := by ring
        rw [e]; exact dvd_sub (dvd_sub hl1 hℓdz') hQ
      have hℓ2 : (ℓ : ℤ) ∣ 2 := by
        rcases ha with rfl | rfl
        · simpa using this
        · simpa using this
      have : ℓ ∣ 2 := by exact_mod_cast hℓ2
      exact hℓodd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 this)
    · -- ℓ ∣ M₂
      have hQ := hQ2 ℓ hℓ h
      apply hQ
      have h3 : (ℓ : ℤ) ∣ (M₂ : ℤ) := Int.natCast_dvd_natCast.2 h
      have hl2 : (ℓ : ℤ) ∣ a₀ - W := dvd_trans h3 (Int.modEq_iff_dvd.1 h2.symm |> fun x => by
        simpa using x)
      have e : W - a = (a₀ - a) - (a₀ - W) := by ring
      rw [e]; exact dvd_sub hℓdz' hl2
  have hcopM' : IsCoprime d (M : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using hcopM
  have hgcd2 : Int.gcd d (2 * M) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact IsCoprime.mul_right hcop2 hcopM'
  have hgcd' : Int.gcd (a₀ - a) ((4 * M : ℕ) : ℤ) = 2 := by
    have : ((4 * M : ℕ) : ℤ) = 2 * (2 * M) := by push_cast; ring
    rw [this, hd, Int.gcd_mul_left, hgcd2]; rfl
  -- (4) the order
  have hpow : (a₀ : ZMod (4 * M)) ^ (2 * o) = 1 := by
    have hmod4 : a₀ ^ (2 * o) ≡ 1 [ZMOD 4] := by
      have h4 : a₀ ^ 2 ≡ 1 [ZMOD 4] := by
        have := ha4.pow 2
        refine this.trans ?_
        rcases ha with rfl | rfl <;> decide
      have := h4.pow o
      simpa [pow_mul] using this
    have hmodM : a₀ ^ (2 * o) ≡ 1 [ZMOD M] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ M).1
      push_cast
      rw [pow_mul, hsq', huo]
    have := (Int.modEq_and_modEq_iff_modEq_mul (m := 4) (n := (M : ℤ))
      (by simpa using hM4.symm)).1 ⟨hmod4, hmodM⟩
    have h' := (ZMod.intCast_eq_intCast_iff _ _ (4 * M)).2 (by simpa using this)
    simpa using h'
  have hdvd : orderOf (a₀ : ZMod (4 * M)) ∣ 2 * o := orderOf_dvd_of_pow_eq_one hpow
  have hL : Nat.lcm 2 (orderOf (a₀ : ZMod (4 * M))) ∣ 2 * o :=
    Nat.lcm_dvd (dvd_mul_right 2 o) hdvd
  obtain ⟨d', hd'⟩ := Nat.dvd_lcm_left 2 (orderOf (a₀ : ZMod (4 * M)))
  have hd'o : d' ∣ o := by
    rw [hd'] at hL
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hL
  have hd'odd : Odd d' := Odd.of_dvd_nat hodd hd'o
  have hfin : Nat.lcm 2 (orderOf (a₀ : ZMod (4 * M))) % 4 = 2 := by
    rw [hd']
    obtain ⟨j, hj⟩ := hd'odd
    omega
  exact ⟨a₀, hsq', ha4, hgcd', hfin⟩

end P246a

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_1_residue (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : AdmissibleMultiplier a b P) :
    ∃ a₀ : ℤ,
      (a₀ : ZMod (multModulus a P)) ^ 2 =
          (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹ ∧
        a₀ ≡ a + 2 [ZMOD 4] ∧ Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2 ∧
        Nat.lcm 2 (orderOf (a₀ : ZMod (4 * multModulus a P))) % 4 = 2 :=
  P246a.solution_aux a b ha hb P hP
