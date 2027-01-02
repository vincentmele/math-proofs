import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import C1

namespace PW2a

lemma not_dvd_of_coprime' {x y p : ℕ} (h : Nat.Coprime x y) (hp : p.Prime) (h1 : p ∣ x) : ¬ p ∣ y := by
  intro h2
  have := Nat.dvd_gcd h1 h2
  rw [h.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma fact_one_of_sqf {P p : ℕ} (hP : Squarefree P) (hp : p.Prime) (hpP : p ∣ P) :
    P.factorization p = 1 := by
  have h1 : P.factorization p ≤ 1 := Squarefree.natFactorization_le_one p hP
  have h2 : 0 < P.factorization p := hp.factorization_pos_of_dvd hP.ne_zero hpP
  omega

/-- The local verification that `G P N` is a base-`a` pseudoprime (the paper, Theorem 8.1, Step 4). -/
lemma pseudo_triple {a G P N : ℕ} (ha : 2 ≤ a) (hG : 0 < G) (hP : 1 < P) (hN : 0 < N)
    (hPnp : ¬ P.Prime) (hGP : Nat.Coprime G P) (hNGP : Nat.Coprime N (G * P))
    (hPsq : Squarefree P) (hNsq : Squarefree N)
    (hcpG : a ^ (G * P * N - 1) ≡ 1 [MOD coprimePart a G]) (hcg : G / coprimePart a G ∣ a)
    (hPd : ∀ p ∈ P.primeFactors, p - 1 ∣ G * P * N - 1)
    (hNd : ∀ p ∈ N.primeFactors, p - 1 ∣ G * P * N - 1) :
    IsPseudoprime a (G * P * N) := by
  have ha0 : a ≠ 0 := by omega
  have hPN : P ≤ G * P * N := by
    calc P = 1 * P * 1 := by ring
      _ ≤ G * P * N := Nat.mul_le_mul (Nat.mul_le_mul hG le_rfl) hN
  have hn2 : 2 ≤ G * P * N := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hpr
    have hPd' : P ∣ G * P * N := ⟨G * N, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd P hPd' with h | h
    · omega
    · exact hPnp (h ▸ hpr)
  · apply pseudo_of_local ha hn2
    intro p hp hpn
    have hfact := fact_mul3 (p := p) (P := P) hG.ne' (by omega) hN.ne'
    have hn1 : 1 ≤ G * P * N := by omega
    have hpa_one : p ∣ a → 1 ≤ a.factorization p := fun h =>
      hp.factorization_pos_of_dvd ha0 h
    rcases (Nat.Prime.dvd_mul hp).mp hpn with hpGP | hpN
    · rcases (Nat.Prime.dvd_mul hp).mp hpGP with hpG | hpP
      · -- p ∣ G
        have hpP : ¬ p ∣ P := not_dvd_of_coprime' hGP hp hpG
        have hpN : ¬ p ∣ N := fun h => not_dvd_of_coprime' hNGP hp h (dvd_mul_of_dvd_left hpG P)
        have hv : (G * P * N).factorization p = G.factorization p := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpP, Nat.factorization_eq_zero_of_not_dvd hpN]
          simp
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => ?_⟩
        · have hcp : (coprimePart a G).factorization p = G.factorization p := by
            rw [cp_fact hG.ne' hp, if_neg hpa]
          have hdvd : p ^ G.factorization p ∣ coprimePart a G := by
            rw [← hcp]; exact Nat.ordProj_dvd _ _
          exact hcpG.of_dvd hdvd
        · exact ((condG_iff hG.ne' ha0).mp hcg) p hp hpa
      · -- p ∣ P
        have hpG : ¬ p ∣ G := fun h => not_dvd_of_coprime' hGP hp h hpP
        have hpN : ¬ p ∣ N := not_dvd_of_coprime' hNGP.symm hp (dvd_mul_of_dvd_right hpP G)
        have hv : (G * P * N).factorization p = 1 := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpN,
            fact_one_of_sqf hPsq hp hpP]
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
        exact fermat_pow hp hpa hn1 (hPd p (Nat.mem_primeFactors.mpr ⟨hp, hpP, by omega⟩))
    · -- p ∣ N
      have hpGP : ¬ p ∣ G * P := not_dvd_of_coprime' hNGP hp hpN
      have hpG : ¬ p ∣ G := fun h => hpGP (dvd_mul_of_dvd_left h P)
      have hpP : ¬ p ∣ P := fun h => hpGP (dvd_mul_of_dvd_right h G)
      have hv : (G * P * N).factorization p = 1 := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpP,
          fact_one_of_sqf hNsq hp hpN]
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
      exact fermat_pow hp hpa hn1 (hNd p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩))

end PW2a
