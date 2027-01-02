import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_6_square_multiplier
import PWExistOdd


/-! ## Proofs: Lemma 7.8 of the paper with `χ = 1` and `G` odd (stage 1; reduction R1 to
`LarsenShiftedCarmichael.lemma_9_6_square_multiplier` of paper 242)

The reduction: apply `lemma_9_6_square_multiplier` with `g := ` the squarefree part of `G`, the modulus `q * G` and
a class `n' ≡ α (mod q)` that is `± 1 (mod 12)` and prime to `G`.  The resulting `P` is `≡ n' (mod q G)`, so it is
prime to `G` and `≡ α (mod q)`, and `λ(P)/2` is prime to `q G`; `G = s² g` makes `G P` a square whenever `g P` is. -/

namespace PW

open LarsenShiftedCarmichael

/-- (Copied verbatim from `PWBases.lean`.) Elementary replacement for Dirichlet's theorem (the notes on the stable form section 3.3, Remark 1): a class `c mod L`
with `c` prime to `L` contains a positive integer prime to any given `M`.  Take `c + L P` with `P` the
product of the primes of `M` not dividing `c`. -/
lemma exists_coprime_modEq {c L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0) (hc : Nat.Coprime c L) :
    ∃ N : ℕ, 0 < N ∧ N ≡ c [MOD L] ∧ Nat.Coprime N M := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ q ∈ M.primeFactors.filter (fun q => ¬ q ∣ c), q := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact Finset.prod_pos
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
  refine ⟨c + L * P, Nat.add_pos_right c (Nat.mul_pos (Nat.pos_of_ne_zero hL) hP0), ?_, ?_⟩
  · unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  · apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    by_cases hqc : q ∣ c
    · have hqLP : q ∣ L * P := (Nat.dvd_add_right hqc).mp hq1
      rcases (Nat.Prime.dvd_mul hq).mp hqLP with hqL | hqP
      · have h1 : q ∣ Nat.gcd c L := Nat.dvd_gcd hqc hqL
        rw [Nat.Coprime.gcd_eq_one hc] at h1
        exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
      · rw [hP] at hqP
        obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqP
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
        subst hqeq
        exact (Finset.mem_filter.mp hp).2 hqc
    · have hqP : q ∣ P := by
        rw [hP]
        exact Finset.dvd_prod_of_mem _
          (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hq2, hM⟩, hqc⟩)
      have h1 : q ∣ L * P := dvd_mul_of_dvd_right hqP L
      exact hqc ((Nat.dvd_add_left h1).mp hq1)

lemma prod_modEq_pow {k M : ℕ} {c : ℤ} (u : Fin k → ℤ) (h : ∀ i, u i ≡ c [ZMOD M]) :
    ∏ i, u i ≡ c ^ k [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have : ∀ i ∈ (Finset.univ : Finset (Fin k)), ((u i : ℤ) : ZMod M) = (c : ZMod M) :=
    fun i _ => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i)
  rw [Finset.prod_congr rfl this]
  simp

/-- (R★) forces `α ≡ (-1)^k (mod 4)` and, when `3 ∣ q`, `α ≡ (-1)^k (mod 3)`. -/
lemma rstar_mod {q : ℕ} {α : ℤ} (hR : RStar q α) (h4q : 4 ∣ q) :
    ∃ k : ℕ, α ≡ (-1) ^ k [ZMOD 4] ∧ (3 ∣ q → α ≡ (-1) ^ k [ZMOD 3]) := by
  obtain ⟨k, u, hk, hu, hprod⟩ := hR
  refine ⟨k, ?_, ?_⟩
  · have h1 : ∏ i, u i ≡ (-1) ^ k [ZMOD 4] := by
      apply prod_modEq_pow
      intro i
      exact ((hu i).2.1).trans (by decide)
    exact (hprod.symm.of_dvd (by exact_mod_cast h4q)).trans h1
  · intro h3
    have h1 : ∏ i, u i ≡ (-1) ^ k [ZMOD 3] := by
      apply prod_modEq_pow
      intro i
      have hi := hu i
      have hne := hi.2.2 3 Nat.prime_three (by norm_num) h3
      have hn3 : ¬ (3 : ℤ) ∣ u i := by
        intro hd
        have := Int.dvd_coe_gcd hd (by exact_mod_cast h3 : (3 : ℤ) ∣ (q : ℤ))
        rw [hi.1] at this
        norm_num at this
      simp only [Int.ModEq, Nat.cast_ofNat] at hne ⊢
      omega
    exact (hprod.symm.of_dvd (by exact_mod_cast h3)).trans h1

/-- A class `n ≡ α (mod q)`, `n ≡ r (mod 3)`, when the two conditions are compatible. -/
lemma crt_pair {q : ℕ} (hq : 0 < q) (α : ℤ) (r : ℕ) (h : 3 ∣ q → α ≡ (r : ℤ) [ZMOD 3]) :
    ∃ n : ℕ, (n : ℤ) ≡ α [ZMOD q] ∧ n ≡ r [MOD 3] := by
  set a : ℕ := (α % q).toNat with ha
  have haz : (a : ℤ) = α % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
  have h1 : (a : ℤ) ≡ α [ZMOD q] := by rw [haz]; exact Int.mod_modEq α q
  have hcomp : a ≡ r [MOD Nat.gcd q 3] := by
    by_cases h3 : 3 ∣ q
    · rw [Nat.gcd_eq_right h3]
      have h2 : (a : ℤ) ≡ α [ZMOD 3] := h1.of_dvd (by exact_mod_cast h3)
      have := h2.trans (h h3)
      exact_mod_cast (Int.natCast_modEq_iff.mp (by exact_mod_cast this))
    · have : Nat.gcd q 3 = 1 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
      rw [this]
      exact Nat.modEq_one
  obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder' hcomp
  refine ⟨n, ?_, hn2⟩
  have : (n : ℤ) ≡ a [ZMOD q] := Int.natCast_modEq_iff.mpr hn1
  exact this.trans h1

/-- (R★) gives a natural number `n₀ ≡ α (mod q)` with `n₀ ≡ ±1 (mod 12)`. -/
lemma rstar_rep {q : ℕ} {α : ℤ} (hq : 0 < q) (h4q : 4 ∣ q) (hR : RStar q α) :
    ∃ n₀ : ℕ, (n₀ : ℤ) ≡ α [ZMOD q] ∧ (n₀ % 12 = 1 ∨ n₀ % 12 = 11) := by
  obtain ⟨k, h4, h3⟩ := rstar_mod hR h4q
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at h4 h3
    obtain ⟨n, hn1, hn2⟩ := crt_pair hq α 1 (fun h => by simpa using h3 h)
    have hn4 : (n : ℤ) ≡ α [ZMOD 4] := hn1.of_dvd (by exact_mod_cast h4q)
    refine ⟨n, hn1, Or.inl ?_⟩
    simp only [Int.ModEq] at hn4 h4
    have : n % 3 = 1 := hn2
    omega
  · rw [ho.neg_one_pow] at h4 h3
    obtain ⟨n, hn1, hn2⟩ := crt_pair hq α 2 (fun h => by
      have := h3 h
      simp only [Int.ModEq] at this ⊢
      push_cast
      omega)
    have hn4 : (n : ℤ) ≡ α [ZMOD 4] := hn1.of_dvd (by exact_mod_cast h4q)
    refine ⟨n, hn1, Or.inr ?_⟩
    simp only [Int.ModEq] at hn4 h4
    have : n % 3 = 2 := hn2
    omega

lemma coprime_of_modEq {q n₀ : ℕ} {α : ℤ} (h : (n₀ : ℤ) ≡ α [ZMOD q]) (hα : Int.gcd α q = 1) :
    Nat.Coprime n₀ q := by
  have hu : IsUnit (α : ZMod q) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hα)
  have h' : ((n₀ : ℤ) : ZMod q) = (α : ZMod q) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  rw [Int.cast_natCast] at h'
  exact (ZMod.isUnit_iff_coprime n₀ q).mp (by rw [h']; exact hu)

/-- Lemma 7.8 of the paper with `χ = 1` and `G` odd, from `lemma_9_6_square_multiplier` of paper 242. -/
theorem lemma78Trivial : Lemma78Trivial := by
  intro q α G hq h4q hαq hG hGodd hR
  obtain ⟨n₀, hn₀α, hn₀12⟩ := rstar_rep hq h4q hR
  have hn₀q : Nat.Coprime n₀ q := coprime_of_modEq hn₀α hαq
  have hn₀3 : Nat.Coprime n₀ 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  -- a class `n' ≡ n₀ (mod 3 q)`, prime to `G`
  obtain ⟨n', hn'pos, hn'n₀, hn'G⟩ := exists_coprime_modEq (c := n₀) (L := 3 * q) (M := G)
    (by positivity) hG.ne' (Nat.Coprime.mul_right hn₀3 hn₀q)
  have h12 : 12 ∣ 3 * q := by
    obtain ⟨t, ht⟩ := h4q
    exact ⟨t, by rw [ht]; ring⟩
  have hn'12 : n' % 12 = 1 ∨ n' % 12 = 11 := by
    have := hn'n₀.of_dvd h12
    have h2 : n' % 12 = n₀ % 12 := this
    omega
  have hn'q : Nat.Coprime n' q := by
    have := hn'n₀.of_dvd (dvd_mul_left q 3)
    have h3 : (n' : ℤ) ≡ α [ZMOD q] := (Int.natCast_modEq_iff.mpr this).trans hn₀α
    exact coprime_of_modEq h3 hαq
  have hn'α : (n' : ℤ) ≡ α [ZMOD q] :=
    (Int.natCast_modEq_iff.mpr (hn'n₀.of_dvd (dvd_mul_left q 3))).trans hn₀α
  -- the squarefree part of G
  obtain ⟨g, s, hGs, hgsq⟩ := Nat.sq_mul_squarefree G
  have hgpos : 0 < g := Nat.pos_of_ne_zero hgsq.ne_zero
  have hgodd : Odd g := hGodd.of_dvd_nat ⟨s ^ 2, by rw [← hGs]; ring⟩
  have hcop : Nat.Coprime n' (q * G) := Nat.Coprime.mul_right hn'q hn'G
  obtain ⟨P, hPsq, hPodd, hPcard, hPp, hLodd, hLq, hLgP, hPinv, hPsquare⟩ :=
    lemma_9_6_square_multiplier (q * G) (by positivity) (n' : ℤ)
      (by rw [Int.gcd_natCast_natCast]; exact hcop)
      ⟨n', Int.ModEq.refl _, by
        unfold PlusMinusOne12
        rcases hn'12 with h | h
        · left; simp only [Int.ModEq]; omega
        · right; simp only [Int.ModEq]; omega⟩
      g hgpos hgodd hgsq
  -- P ≡ n' (mod q G)
  have hPn' : (P : ZMod (q * G)) = (n' : ZMod (q * G)) := by
    have hu : IsUnit ((n' : ℤ) : ZMod (q * G)) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have := congrArg (fun z => ((n' : ℤ) : ZMod (q * G)) * z) hPinv
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, mul_one] at this
    simpa using this
  have hPmod : P ≡ n' [MOD q * G] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hPn'
  have hPcop : Nat.Coprime P (q * G) := by
    have := (hPmod.gcd_eq : Nat.gcd P (q * G) = Nat.gcd n' (q * G))
    exact this.trans hcop
  have hPq : Nat.Coprime P q := Nat.Coprime.coprime_mul_right_right hPcop
  have hPG : Nat.Coprime P G := Nat.Coprime.coprime_mul_left_right hPcop
  refine ⟨P, hPsq, hPodd, hPq, hPcard, ?_, hLodd, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨(hPp p hp).1, fun hpG => ?_⟩
    have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have := Nat.Coprime.coprime_dvd_left hpP hPG
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hpG)
  · exact Nat.Coprime.coprime_mul_right_right hLq
  · exact Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_left_right hLq)
      (Nat.Coprime.coprime_mul_left_right hLgP)
  · have hPq' : P ≡ n' [MOD q] := hPmod.of_dvd (dvd_mul_right q G)
    have h1 : (P : ZMod q) = (α : ZMod q) := by
      have h2 : (P : ℤ) ≡ α [ZMOD q] := (Int.natCast_modEq_iff.mpr hPq').trans hn'α
      have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h2
      simpa using this
    have hu : IsUnit (α : ZMod q) := by
      rw [ZMod.coe_int_isUnit_iff_isCoprime]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hαq)
    rw [h1]
    exact ZMod.inv_mul_of_unit _ hu
  · have hG' : (G : ZMod (carLam P / 2)) = (s : ZMod (carLam P / 2)) ^ 2 * (g : ZMod (carLam P / 2)) := by
      rw [← hGs]; push_cast; ring
    have : (((G * P : ℕ)) : ZMod (carLam P / 2)) =
        (s : ZMod (carLam P / 2)) ^ 2 * (((g * P : ℕ)) : ZMod (carLam P / 2)) := by
      push_cast
      rw [hG']; ring
    show IsSquare (((G * P : ℕ)) : ZMod (carLam P / 2))
    rw [this]
    exact (IsSquare.sq _ |>.mul hPsquare)

/-! ### Controls of the statement file -/

theorem control_RStar_12_1 : Control_RStar_12_1 := by
  refine ⟨2, ![11, 11], le_rfl, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> decide +kernel
  · intro ℓ hℓ h2 hd
    have hle : ℓ ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases ℓ <;> first | (exfalso; revert hℓ; norm_num; done) | omega | (fin_cases i <;> decide +kernel)
  · decide +kernel

/-- The negative control: (R★) fails for `q = 12`, `α = 5`, by `rstar_mod` (the proof of the necessity of
(R1) in the paper, Lemma 7.7). -/
theorem control_not_RStar_12_5 : Control_not_RStar_12_5 := by
  intro hR
  obtain ⟨k, h4, h3⟩ := rstar_mod (q := 12) hR (by norm_num)
  have h3 := h3 (by norm_num)
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at h3
    revert h3
    decide
  · rw [ho.neg_one_pow] at h4
    revert h4
    decide

end PW

#print axioms PW.lemma78Trivial
#print axioms PW.control_RStar_12_1
#print axioms PW.control_not_RStar_12_5
