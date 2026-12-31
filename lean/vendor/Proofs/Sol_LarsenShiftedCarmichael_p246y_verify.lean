/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246y_verify`, Prove2Me theorem 41c98fc5-e75b-5e84-b6d8-e3ac539fdf89
  https://prove2.me/theorems/41c98fc5-e75b-5e84-b6d8-e3ac539fdf89
Submission 0ba7333e-8685-41d7-83d3-ea47d3b33b2c by vincentmele,
  submitted 2026-12-29 23:07 UTC, accepted 2026-12-29 23:08 UTC.
Statement by vincentmele, published 2026-12-29 23:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246y_verify`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246y_sqmod

namespace P257Y6


private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hxy
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs x hx) (hs y hy)).2 hxy)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

private lemma carm_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ArithmeticFunction.carmichael p = p - 1 := by
  have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
  simpa [Nat.totient_prime hp] using this

open LarsenShiftedCarmichael in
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



open LarsenShiftedCarmichael in
private theorem verify (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q])
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) := by
  have hg0 : 0 < g := hgodd.pos
  have hpkS : pk ∉ S := fun h => by have := (hS pk h).2.2.2; omega
  set T := insert pk S with hT
  have hTp : ∀ p ∈ T, p.Prime ∧ p % 4 = 3 ∧ g < p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | h
    · exact hpk
    · exact ⟨(hS p h).1, (hS p h).2.1, (hS p h).2.2.1⟩
  have hT2 : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hTp p hp).1, by have := (hTp p hp).2.1; omega⟩
  set P : ℕ := pk * ∏ p ∈ S, p with hP
  have hPT : P = ∏ p ∈ T, p := by rw [hT, Finset.prod_insert hpkS]
  have hPpf : P.primeFactors = T := by
    rw [hPT]; exact Nat.primeFactors_prod (fun p hp => (hTp p hp).1)
  have hPpos : 0 < P := by
    rw [hPT]; exact Finset.prod_pos (fun p hp => (hTp p hp).1.pos)
  have hPodd : Odd P := by
    rw [hPT]
    exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (by have := (hTp p hp).2.1; omega))
  have hcardT : 2 ≤ T.card := by
    rw [hT, Finset.card_insert_of_notMem hpkS]
    have := hSne.card_pos; omega
  -- the Carmichael function
  have hlam : carLam P = T.lcm (fun p => p - 1) := by rw [hPT]; exact carLam_eq T hT2
  set ML : ℕ := ∏ p ∈ T, (p - 1) / 2 with hML
  have hMLodd : Odd ML :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (by have := (hTp p hp).2.1; omega))
  have hlamdvd : carLam P ∣ 2 * ML := by
    rw [hlam]
    apply Finset.lcm_dvd
    intro p hp
    have h2 : p - 1 = 2 * ((p - 1) / 2) := by have := (hTp p hp).2.1; omega
    rw [h2]
    exact Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun p => (p - 1) / 2) hp)
  have hlameven : 2 ∣ carLam P := by
    obtain ⟨p, hp⟩ : T.Nonempty := ⟨pk, Finset.mem_insert_self _ _⟩
    rw [hlam]
    have h2 : 2 ∣ p - 1 := by have := (hTp p hp).2.1; omega
    exact h2.trans (Finset.dvd_lcm (f := fun p => p - 1) hp)
  obtain ⟨L', hL'⟩ := hlameven
  have hL'dvd : L' ∣ ML := by
    rw [hL'] at hlamdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hlamdvd
  have hdiv2 : carLam P / 2 = L' := by rw [hL']; omega
  have hL'odd : Odd L' := Odd.of_dvd_nat hMLodd hL'dvd
  -- coprimality of the M_p
  have hcopT : ∀ p ∈ T, Nat.Coprime ((p - 1) / 2) q ∧ Nat.Coprime ((p - 1) / 2) (g * P) := by
    intro p hp
    have hc : Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p') := by
      rcases Finset.mem_insert.1 hp with rfl | h
      · exact hcopk
      · exact hcopS p h
    have hcq : Nat.Coprime ((p - 1) / 2) q :=
      Nat.Coprime.coprime_dvd_right (by
        exact (dvd_mul_right q g).trans (dvd_mul_right _ _)) hc
    have hcg : Nat.Coprime ((p - 1) / 2) g :=
      Nat.Coprime.coprime_dvd_right (by
        exact (dvd_mul_left g q).trans (dvd_mul_right _ _)) hc
    have hcS : Nat.Coprime ((p - 1) / 2) (∏ p' ∈ S, p') :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc
    have hcpk : Nat.Coprime ((p - 1) / 2) pk := by
      have hlt : (p - 1) / 2 < pk := by
        have hpp : p ≤ pk := by
          rcases Finset.mem_insert.1 hp with rfl | h
          · exact le_rfl
          · exact (hS p h).2.2.2.le
        omega
      have hpos : 0 < (p - 1) / 2 := by have := (hTp p hp).1.two_le; have := (hTp p hp).2.1; omega
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpk.1]
      intro hd
      have := Nat.le_of_dvd hpos hd
      omega
    refine ⟨hcq, ?_⟩
    rw [hP]
    exact Nat.Coprime.mul_right hcg (Nat.Coprime.mul_right hcpk hcS)
  have hMLq : Nat.Coprime ML q := Nat.Coprime.prod_left (fun p hp => (hcopT p hp).1)
  have hMLgP : Nat.Coprime ML (g * P) := Nat.Coprime.prod_left (fun p hp => (hcopT p hp).2)
  refine ⟨P, ?_, hPodd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPT]; exact squarefree_prod_primes T (fun p hp => (hTp p hp).1)
  · rw [hPpf]; exact hcardT
  · intro p hp
    rw [hPpf] at hp
    refine ⟨(hTp p hp).2.1, fun hd => ?_⟩
    have := Nat.le_of_dvd hg0 hd
    have := (hTp p hp).2.2
    omega
  · rw [hdiv2]; exact hL'odd
  · rw [hdiv2]; exact Nat.Coprime.coprime_dvd_left hL'dvd hMLq
  · rw [hdiv2]; exact Nat.Coprime.coprime_dvd_left hL'dvd hMLgP
  · -- a⁻¹ P = 1
    have hPa : (P : ZMod q) = (a : ZMod q) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hmod
      simpa using this
    rw [hPa]
    have hunit : IsUnit (a : ZMod q) := by
      have hc : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 ha
      obtain ⟨u, w, huw⟩ := hc
      refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q), ?_⟩
      have h1 : ((u * a + w * q : ℤ) : ZMod q) = 1 := by rw [huw]; simp
      push_cast at h1
      rw [ZMod.natCast_self, mul_zero, add_zero] at h1
      rw [mul_comm]; exact h1
    exact ZMod.inv_mul_of_unit _ hunit
  · rw [hdiv2]
    have hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ L' → jacobiSym ((g * P : ℕ) : ℤ) ℓ = 1 := by
      intro ℓ hℓ hd
      exact hsq ℓ hℓ (hd.trans hL'dvd)
    have := LarsenShiftedCarmichael.p246y_sqmod L' hL'odd ((g * P : ℕ) : ℤ) hu
    simpa using this


end P257Y6

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246y_verify (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q])
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) :=
  P257Y6.verify q g hq hgodd a ha S hSne pk hS hpk hcopS hcopk hmod hsq
