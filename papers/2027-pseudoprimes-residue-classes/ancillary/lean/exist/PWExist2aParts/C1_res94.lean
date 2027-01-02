import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1

namespace PW2a

/-! ### The statement of Lemma 7.7 with `a = 1` in paper 242 (`LarsenShiftedCarmichael.lemma_9_4_residues`),
copied from `vendor/Theorems/Thm_LarsenShiftedCarmichael_lemma_9_4_residues.lean`.  It is used as a
hypothesis of the core theorems and instantiated at the end. -/

def Res94 : Prop :=
  ∀ (q : ℕ) (_ : 0 < q) (a : ℤ) (_ : Int.gcd a q = 1)
    (_ : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])),
    ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ as : Fin k → ℤ,
      (∀ i, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
        ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) ∧
      (∏ i, as i) ≡ a [ZMOD q]

lemma lcm_four {Q : ℕ} (h : 4 ∣ Q) : Nat.lcm Q 4 = Q :=
  Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl h) (Nat.dvd_lcm_left _ _)

/-- (R★) for the class of `t` modulo `Q`, from Lemma 7.7 (`lemma_9_4_residues`). -/
lemma rstar_of_res94 (h94 : Res94) {Q t : ℕ} (hQ : 0 < Q) (h4Q : 4 ∣ Q) (htQ : Nat.Coprime t Q)
    (ht12 : t % 12 = 1 ∨ t % 12 = 11) : PW.RStar Q (t : ℤ) := by
  obtain ⟨k, hk, as, has, hprod⟩ := h94 Q hQ (t : ℤ) (by rw [Int.gcd_natCast_natCast]; exact htQ)
    ⟨(t : ℤ), Int.ModEq.refl _, by
      rcases ht12 with h | h
      · left; simp only [Int.ModEq]; omega
      · right; simp only [Int.ModEq]; omega⟩
  refine ⟨k, as, by omega, fun i => ⟨?_, (has i).2.1, ?_⟩, hprod⟩
  · have := (has i).1
    rwa [lcm_four h4Q] at this
  · intro ℓ hℓ hℓ2 hℓQ hcon
    apply (has i).2.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓQ, hQ.ne'⟩) hℓ2
    have := (Int.modEq_iff_dvd).mp hcon.symm
    simpa using this

lemma fact_mul3 {G P N p : ℕ} (hG : G ≠ 0) (hP : P ≠ 0) (hN : N ≠ 0) :
    (G * P * N).factorization p = G.factorization p + P.factorization p + N.factorization p := by
  rw [Nat.factorization_mul (Nat.mul_ne_zero hG hP) hN, Nat.factorization_mul hG hP]
  simp [Finsupp.add_apply]

lemma fermat_pow {a p n : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hn : 1 ≤ n) (hd : p - 1 ∣ n - 1) :
    a ^ (n - 1) ≡ 1 [MOD p ^ 1] := by
  have hcop : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
  obtain ⟨t, ht⟩ := hd
  rw [ht, pow_mul, pow_one]
  have := (Nat.ModEq.pow_totient hcop)
  rw [Nat.totient_prime hp] at this
  simpa using this.pow t

end PW2a
