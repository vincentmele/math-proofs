import Mathlib
import PWExist2aStatement

namespace PW2a

/-! ### Basic lemmas on `coprimePart`, `ell`, congruences (copied from `PWStable.lean`, namespace changed) -/

lemma cp_dvd_self {a n : ℕ} (hn : n ≠ 0) :
    coprimePart a n ∣ n ∧ Nat.Coprime (coprimePart a n) a := by
  have hne : ((Nat.divisors n).filter (fun d => Nat.Coprime d a)).Nonempty :=
    ⟨1, by simp [Nat.mem_divisors, hn]⟩
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold coprimePart
  rw [hdeq]
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  exact ⟨hd.1.1, hd.2⟩

lemma cp_le {a n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hc : Nat.Coprime d a) :
    d ≤ coprimePart a n := by
  unfold coprimePart
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hc⟩)

lemma cp_pos {a n : ℕ} (hn : n ≠ 0) : 0 < coprimePart a n :=
  lt_of_lt_of_le one_pos (cp_le hn (one_dvd n) (Nat.coprime_one_left a))

/-- Every divisor of `n` coprime to `a` divides `n_a`. -/
lemma cp_dvd_of {a n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hc : Nat.Coprime d a) :
    d ∣ coprimePart a n := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := a) hn
  have hl : Nat.lcm d (coprimePart a n) ∣ n := Nat.lcm_dvd hd h1
  have hlc : Nat.Coprime (Nat.lcm d (coprimePart a n)) a :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_left hc h2)
  have hle : Nat.lcm d (coprimePart a n) ≤ coprimePart a n := cp_le hn hl hlc
  have hle' : coprimePart a n ≤ Nat.lcm d (coprimePart a n) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by rintro rfl; simp at hd; exact hn hd)
      (cp_pos hn).ne')) (Nat.dvd_lcm_right _ _)
  have : Nat.lcm d (coprimePart a n) = coprimePart a n := le_antisymm hle hle'
  rw [← this]
  exact Nat.dvd_lcm_left _ _

/-- The valuations of `n_a`. -/
lemma cp_fact {a n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (coprimePart a n).factorization p = if p ∣ a then 0 else n.factorization p := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := a) hn
  have hc0 : coprimePart a n ≠ 0 := (cp_pos hn).ne'
  split_ifs with hpa
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have : p ∣ Nat.gcd (coprimePart a n) a := Nat.dvd_gcd hd hpa
    rw [h2] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · apply le_antisymm
    · exact (Nat.factorization_le_iff_dvd hc0 hn).mpr h1 p
    · have hcp : Nat.Coprime (p ^ n.factorization p) a :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
      have hd : p ^ n.factorization p ∣ coprimePart a n :=
        cp_dvd_of hn (Nat.ordProj_dvd n p) hcp
      exact (hp.pow_dvd_iff_le_factorization hc0).mp hd

lemma cp_dvd_cp {a x y : ℕ} (hy : y ≠ 0) (hxy : x ∣ y) :
    coprimePart a x ∣ coprimePart a y := by
  have hx : x ≠ 0 := ne_zero_of_dvd_ne_zero hy hxy
  exact cp_dvd_of hy ((cp_dvd_self hx).1.trans hxy) (cp_dvd_self hx).2

lemma cp_mul {a x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    coprimePart a (x * y) = coprimePart a x * coprimePart a y := by
  have hxy : x * y ≠ 0 := Nat.mul_ne_zero hx hy
  refine Nat.eq_of_factorization_eq (cp_pos hxy).ne'
    (Nat.mul_ne_zero (cp_pos hx).ne' (cp_pos hy).ne') fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (cp_pos hx).ne' (cp_pos hy).ne', Finsupp.add_apply,
      cp_fact hxy hp, cp_fact hx hp, cp_fact hy hp, Nat.factorization_mul hx hy, Finsupp.add_apply]
    split_ifs <;> simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma cp_of_coprime {a n : ℕ} (hn : n ≠ 0) (hc : Nat.Coprime n a) : coprimePart a n = n :=
  le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (cp_dvd_self hn).1) (cp_le hn dvd_rfl hc)

lemma cp_eq_one {c u : ℕ} (hu : u ≠ 0) (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ c) :
    coprimePart c u = 1 := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := c) hu
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have : p ∣ Nat.gcd (coprimePart c u) c := Nat.dvd_gcd hpd (h p hp (hpd.trans h1))
  rw [h2] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- `(ii)` in terms of valuations. -/
lemma condG_iff {a g : ℕ} (hg : g ≠ 0) (ha : a ≠ 0) :
    g / coprimePart a g ∣ a ↔
      ∀ p : ℕ, p.Prime → p ∣ a → g.factorization p ≤ a.factorization p := by
  obtain ⟨hc, -⟩ := cp_dvd_self (a := a) hg
  have hc0 : coprimePart a g ≠ 0 := (cp_pos hg).ne'
  have hq0 : g / coprimePart a g ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hc0 h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hc) (not_le.mpr h)
  have hv : ∀ p : ℕ, p.Prime →
      (g / coprimePart a g).factorization p = if p ∣ a then g.factorization p else 0 := by
    intro p hp
    rw [Nat.factorization_div hc, Finsupp.tsub_apply, cp_fact hg hp]
    split_ifs <;> simp
  constructor
  · intro hd p hp hpa
    have := (Nat.factorization_le_iff_dvd hq0 ha).mpr hd p
    rw [hv p hp, if_pos hpa] at this
    exact this
  · intro h
    refine (Nat.factorization_le_iff_dvd hq0 ha).mp fun p => ?_
    by_cases hp : p.Prime
    · rw [hv p hp]
      split_ifs with hpa
      · exact h p hp hpa
      · exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma ell_dvd_iff {a n k : ℕ} : ell a n ∣ k ↔ a ^ k ≡ 1 [MOD n] := by
  unfold ell
  rw [orderOf_dvd_iff_pow_eq_one]
  have := ZMod.natCast_eq_natCast_iff (a ^ k) 1 n
  simp only [Nat.cast_pow, Nat.cast_one] at this
  exact this

lemma pow_ell {a n : ℕ} : a ^ ell a n ≡ 1 [MOD n] := ell_dvd_iff.mp dvd_rfl

lemma ell_dvd_ell {a n n' : ℕ} (h : n ∣ n') : ell a n ∣ ell a n' :=
  ell_dvd_iff.mpr (pow_ell.of_dvd h)

lemma ell_ne_zero {a n : ℕ} (hn : n ≠ 0) (hc : Nat.Coprime a n) : ell a n ≠ 0 := by
  intro h
  have : ell a n ∣ Nat.totient n := ell_dvd_iff.mpr (Nat.ModEq.pow_totient hc)
  rw [h] at this
  exact (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne' (Nat.eq_zero_of_zero_dvd this)

lemma exists_inv {g ℓ : ℕ} (h : Nat.Coprime g ℓ) : ∃ y : ℕ, g * y ≡ 1 [MOD ℓ] := by
  rcases Nat.lt_or_ge 1 ℓ with hl | hl
  · obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hl
    exact ⟨y, by unfold Nat.ModEq; rw [hy, Nat.mod_eq_of_lt hl]⟩
  · interval_cases ℓ
    · have : g = 1 := by simpa using h
      subst this
      exact ⟨1, Nat.ModEq.refl _⟩
    · exact ⟨0, Nat.modEq_one⟩

lemma coprime_of_mul_modEq_one {g y ℓ : ℕ} (h : g * y ≡ 1 [MOD ℓ]) :
    Nat.Coprime g ℓ ∧ Nat.Coprime y ℓ := by
  have : Nat.Coprime (g * y) ℓ := by
    unfold Nat.Coprime; rw [h.gcd_eq]; simp
  exact Nat.coprime_mul_iff_left.mp this

/-- Elementary replacement for Dirichlet's theorem (the notes on the stable form section 3.3, Remark 1): a class `c mod L`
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

lemma exists_N {n₁ n₂ x₁ x₂ M : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hM : M ≠ 0)
    (hcomp : x₁ ≡ x₂ [MOD Nat.gcd n₁ n₂]) (hc₁ : Nat.Coprime x₁ n₁) (hc₂ : Nat.Coprime x₂ n₂) :
    ∃ N : ℕ, 0 < N ∧ N ≡ x₁ [MOD n₁] ∧ N ≡ x₂ [MOD n₂] ∧ Nat.Coprime N M := by
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder' hcomp
  have c1 : Nat.Coprime x n₁ := by unfold Nat.Coprime; rw [hx1.gcd_eq]; exact hc₁
  have c2 : Nat.Coprime x n₂ := by unfold Nat.Coprime; rw [hx2.gcd_eq]; exact hc₂
  have c : Nat.Coprime x (Nat.lcm n₁ n₂) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right c1 c2)
  obtain ⟨N, hN0, hN, hNM⟩ := exists_coprime_modEq (Nat.lcm_ne_zero hn₁ hn₂) hM c
  exact ⟨N, hN0, (hN.of_dvd (Nat.dvd_lcm_left _ _)).trans hx1,
    (hN.of_dvd (Nat.dvd_lcm_right _ _)).trans hx2, hNM⟩

lemma coprime_lcm {b x y : ℕ} (h1 : Nat.Coprime b x) (h2 : Nat.Coprime b y) :
    Nat.Coprime b (Nat.lcm x y) :=
  Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul x y) (Nat.Coprime.mul_right h1 h2)
end PW2a
