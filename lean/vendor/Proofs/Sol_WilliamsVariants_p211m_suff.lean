import Mathlib
import Definitions.Def_ShuniaWilliams
import Theorems.Thm_ShuniaWilliams_howe_criterion_order_two
import Theorems.Thm_WilliamsVariants_p211m_local_frob

open Polynomial

namespace P211m

private lemma dvd_of_forall {n : ℕ} (hsq : Squarefree n) (c : ℤ)
    (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ c) : (n : ℤ) ∣ c := by
  by_cases hc : c = 0
  · simp [hc]
  rw [Int.natCast_dvd]
  have hk : c.natAbs ≠ 0 := by simpa using hc
  have := (Nat.prod_primeFactors_dvd_iff (n := n) (k := c.natAbs) hk).2 (by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, Int.natCast_dvd.1 (h p (Nat.mem_primeFactors.2 hp)), hk⟩)
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at this

end P211m

theorem _root_.P2MRelease.sol_WilliamsVariants_p211m_suff (n : ℕ) (hn : 2 ≤ n) (h : n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) :
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A ^ n).charpoly).map (Int.castRingHom (ZMod n)) =
        (A.charpoly).map (Int.castRingHom (ZMod n)) := by
  intro A
  have hn1 : 1 < n := hn
  haveI : NeZero n := ⟨by omega⟩
  have hmap : ∀ (q : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ),
      (B ^ n).charpoly.map (Int.castRingHom (ZMod q)) =
        ((B.map (Int.castRingHom (ZMod q))) ^ n).charpoly := by
    intro q B
    rw [← Matrix.charpoly_map, Matrix.map_pow]
  rcases h with hpr | hc
  · haveI : Fact n.Prime := ⟨hpr⟩
    rw [hmap, ← Matrix.charpoly_map]
    exact ZMod.charpoly_pow_card _
  · have hpr : ¬ n.Prime := hc.2.1
    obtain ⟨hsq, hcrit⟩ := (ShuniaWilliams.howe_criterion_order_two n hn1 hpr).1 hc
    ext k
    simp only [coeff_map, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine P211m.dvd_of_forall hsq _ (fun p hp => ?_)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hpp⟩
    obtain ⟨i, hi⟩ := hcrit p hp 2 (by norm_num) (by norm_num)
    have key := WilliamsVariants.p211m_local_frob p n (by omega) ⟨i, hi⟩
      (A.map (Int.castRingHom (ZMod p)))
    have key2 : (A ^ n).charpoly.map (Int.castRingHom (ZMod p)) =
        A.charpoly.map (Int.castRingHom (ZMod p)) := by
      rw [hmap, key, ← Matrix.charpoly_map]
    have := congrArg (fun q => q.coeff k) key2
    simp only [coeff_map, eq_intCast] at this
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 this
