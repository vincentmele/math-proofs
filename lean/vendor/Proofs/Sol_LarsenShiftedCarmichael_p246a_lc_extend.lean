/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246a_lc_extend`, Prove2Me theorem 4029ed86-bc45-5ffb-bfd1-cdc1bdce0d11
  https://prove2.me/theorems/4029ed86-bc45-5ffb-bfd1-cdc1bdce0d11
Submission 97271ea3-0968-43ca-ae85-1d46e60ed1ce by vincentmele,
  submitted 2026-12-30 19:20 UTC, accepted 2026-12-30 19:22 UTC.
Statement by vincentmele, published 2026-12-30 19:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_extend`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace P261E
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (M L : ℕ) :
    lambdaA (-1) M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, p + 1 ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h
      refine ⟨fun h1 => absurd h1 hM, fun p hp => ?_⟩
      have := h p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rwa [e] at this
    · rintro ⟨-, h⟩ p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rw [e]; exact h p hp

private lemma lam_even {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA (-1) n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have h2 : 2 ∣ p + 1 := by obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2; exact ⟨j + 1, by omega⟩
    exact h2.trans (((lam_dvd_iff n _).1 dvd_rfl).2 p hpf)

private lemma lam_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    lambdaA (-1) (a * b) = Nat.lcm (lambdaA (-1) a) (lambdaA (-1) b) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hab : Odd (a * b) := ha.mul hb
  apply Nat.dvd_antisymm
  · refine (lam_dvd_iff _ _).2 ⟨fun h => ?_, fun p hp => ?_⟩
    · have : a = 1 := Nat.eq_one_of_mul_eq_one_right h
      subst this
      exact (lam_even ha).trans (Nat.dvd_lcm_left _ _)
    · rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (((lam_dvd_iff a _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_left _ _)
      · exact (((lam_dvd_iff b _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_left _ hp)
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_right _ hp)


private lemma lam_pos (M : ℕ) : 0 < lambdaA (-1) M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    omega


/-- Congruent integers have the same gcd with the modulus. -/
private theorem gcd_congr_mod (x y : ℤ) (n : ℕ) (h : x ≡ y [ZMOD n]) : Int.gcd x n = Int.gcd y n := by
  have key : ∀ x y : ℤ, (n : ℤ) ∣ y - x → Int.gcd y n ∣ Int.gcd x n := by
    intro x y hxy
    have hy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
    have hn : ((Int.gcd y n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right y n
    have h2 : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
      have : x = y - (y - x) := by ring
      rw [this]; exact dvd_sub hy (dvd_trans hn hxy)
    have h3 := Int.dvd_coe_gcd h2 hn
    exact_mod_cast h3
  have h1 : (n : ℤ) ∣ y - x := Int.modEq_iff_dvd.1 h
  have h1' : (n : ℤ) ∣ x - y := by
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  exact Nat.dvd_antisymm (key y x h1') (key x y h1)


private theorem gcd_lcm_distrib (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have h1 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have h2 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_right hc
  have h3 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_right hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hc) (Nat.lcm_ne_zero h2 h3)
  intro p
  rw [Nat.factorization_gcd h1 hc, Nat.factorization_lcm ha hb, Nat.factorization_lcm h2 h3,
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega


private lemma crt2 (a b : ℤ) (m n : ℕ) (h : a ≡ b [ZMOD (Nat.gcd m n : ℕ)]) :
    ∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  have hb := Nat.gcd_eq_gcd_ab m n
  refine ⟨a + (m : ℤ) * (Nat.gcdA m n * k), ?_, ?_⟩
  · exact Int.modEq_iff_dvd.2 ⟨-(Nat.gcdA m n * k), by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨Nat.gcdB m n * k, by linear_combination hk + k * hb⟩


private lemma lam_prime {p : ℕ} (hp : p.Prime) : lambdaA (-1) p = p + 1 := by
  unfold lambdaA
  rw [if_neg hp.ne_one, Nat.Prime.primeFactors hp, Finset.lcm_singleton]
  simp only [normalize_eq]
  omega

private lemma lam_dvd_prod {g : ℕ} (hg : g ≠ 1) :
    lambdaA (-1) g ∣ ∏ ℓ ∈ g.primeFactors, (ℓ + 1) := by
  refine (lam_dvd_iff g _).2 ⟨fun h => absurd h hg, fun ℓ hℓ => ?_⟩
  exact Finset.dvd_prod_of_mem (fun ℓ => ℓ + 1) hℓ

private lemma lcm_dvd_int {a b : ℕ} {x : ℤ} (ha : (a : ℤ) ∣ x) (hb : (b : ℤ) ∣ x) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ x :=
  Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 ha) (Int.natCast_dvd.1 hb))

end P261E

open LarsenShiftedCarmichael P261E in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_extend (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpm : m + 1 < p)
    (hpg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r m → ¬ ℓ ∣ p + 1)
    (hpr : ((Nat.gcd m (p + 1) : ℕ) : ℤ) ∣ r + 1) :
    ∃ r₁ : ℤ, r₁ ≡ r [ZMOD m] ∧ r₁ ≡ 0 [ZMOD p] ∧ IsLCCompatible r₁ (p * m) ∧
      Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      lambdaA (-1) (p * Int.gcd r m) = Nat.lcm (lambdaA (-1) (Int.gcd r m)) (p + 1) := by
  set g := Int.gcd r m with hg
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hgle : g ≤ m := Nat.le_of_dvd hm hgm
  obtain ⟨hGsq, hGcop, hC2, hC3⟩ := hr
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hgodd : Odd g :=
    Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hGcop)
  have hglam : Nat.Coprime g (lambdaA (-1) g) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hGcop
  have hpm' : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
    have := Nat.le_of_dvd hm h; omega)
  have hpg' : Nat.Coprime p g := Nat.Coprime.coprime_dvd_right hgm hpm'
  obtain ⟨r₁, hr₁m, hr₁p⟩ := crt2 r 0 m p (by
    rw [Nat.Coprime.gcd_eq_one hpm'.symm]; exact Int.modEq_one)
  have hpr₁ : p ∣ r₁.natAbs := Int.natCast_dvd.1 (Int.modEq_zero_iff_dvd.1 hr₁p)
  have hgcd : Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * g := by
    have e2 := Nat.Coprime.gcd_mul r₁.natAbs hpm'
    have e3 : Nat.gcd r₁.natAbs p = p := Nat.gcd_eq_right hpr₁
    have e4 : Nat.gcd r₁.natAbs m = g := (gcd_congr_mod r₁ r m hr₁m :)
    calc Int.gcd r₁ ((p * m : ℕ) : ℤ) = Nat.gcd r₁.natAbs (p * m) := rfl
      _ = Nat.gcd r₁.natAbs p * Nat.gcd r₁.natAbs m := e2
      _ = p * g := by rw [e3, e4]
  have hsqpg : Squarefree (p * g) := (Nat.squarefree_mul hpg').2 ⟨hp.squarefree, hGsq⟩
  have hlam1 : lambdaA (-1) (p * g) = Nat.lcm (lambdaA (-1) g) (p + 1) := by
    rw [lam_mul hpodd hgodd, lam_prime hp, Nat.lcm_comm]
  have hpl : Nat.Coprime p (lambdaA (-1) g) := by
    by_cases hg1 : g = 1
    · have h2 : lambdaA (-1) g = 2 := by rw [hg1]; simp [lambdaA]
      rw [h2]; exact Nat.coprime_two_right.2 hpodd
    · refine Nat.Coprime.coprime_dvd_right (lam_dvd_prod hg1) ?_
      refine Nat.Coprime.prod_right (fun ℓ hℓ => ?_)
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => ?_)
      have hℓg := Nat.le_of_dvd hgpos (Nat.dvd_of_mem_primeFactors hℓ)
      have := Nat.le_of_dvd (by omega) h
      omega
  have hgp1 : Nat.Coprime g (p + 1) :=
    Nat.coprime_of_dvd (fun ℓ hℓ hℓg hℓp => hpg ℓ hℓ hℓg hℓp)
  have hpp1 : Nat.Coprime p (p + 1) := by simp
  have hpL : Nat.Coprime p (Nat.lcm (lambdaA (-1) g) (p + 1)) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right hpl hpp1)
  have hpgL : Nat.Coprime (p * g) (Nat.lcm (lambdaA (-1) g) (p + 1)) := by
    refine Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right ?_ ?_)
    · exact Nat.Coprime.mul_left hpl hglam
    · exact Nat.Coprime.mul_left hpp1 hgp1
  have hpg2 : Nat.Coprime (p * g) 2 := Nat.coprime_two_right.2 (hpodd.mul hgodd)
  have hmod9 : ((p * m : ℕ) : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by
    exact Int.modEq_zero_iff_dvd.2 (by push_cast; exact dvd_mul_left _ _)
  refine ⟨r₁, hr₁m, hr₁p, ?_, hgcd, hlam1⟩
  unfold IsLCCompatible
  rw [hgcd, hlam1]
  refine ⟨hsqpg, Nat.Coprime.mul_right hpg2 hpgL, ?_, ?_⟩
  · have e : Nat.gcd (Nat.lcm (lambdaA (-1) g) (p + 1)) (p * m) =
        Nat.gcd (Nat.lcm (lambdaA (-1) g) (p + 1)) m :=
      Nat.Coprime.gcd_mul_left_cancel_right m hpL
    rw [e, gcd_lcm_distrib _ _ _ (lam_pos g).ne' (by omega) hm.ne']
    have h1 : ((Nat.gcd (lambdaA (-1) g) m : ℕ) : ℤ) ∣ r + 1 := hC2
    have h2 : ((Nat.gcd (p + 1) m : ℕ) : ℤ) ∣ r + 1 := by rw [Nat.gcd_comm]; exact hpr
    have h3 := lcm_dvd_int h1 h2
    have hDm : (((Nat.lcm (Nat.gcd (lambdaA (-1) g) m) (Nat.gcd (p + 1) m) : ℕ)) : ℤ) ∣ (m : ℤ) := by
      exact_mod_cast Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have h4 := hDm.trans (Int.modEq_iff_dvd.1 hr₁m.symm)
    have e2 : r₁ + 1 = (r + 1) + (r₁ - r) := by ring
    rw [e2]
    exact dvd_add h3 h4
  · intro h3 h9
    have hp3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
      omega
    have h3g : 3 ∣ g := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
      · exact absurd h hp3
      · exact h
    have h9m : 9 ∣ m := by
      have hc : Nat.Coprime 9 p := by
        have : Nat.Coprime 3 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hp3
        simpa using Nat.Coprime.pow_left 2 this
      exact hc.dvd_of_dvd_mul_left h9
    have h9r := hC3 h3g h9m
    exact (Int.ModEq.of_dvd (by exact_mod_cast h9m) hr₁m).trans h9r
