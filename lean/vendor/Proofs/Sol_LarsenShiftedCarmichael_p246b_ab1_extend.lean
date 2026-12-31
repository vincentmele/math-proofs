/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_extend`, Prove2Me theorem e3573f09-4f14-5b1c-b31e-fc448b3e3d8c
  https://prove2.me/theorems/e3573f09-4f14-5b1c-b31e-fc448b3e3d8c
Submission ad17acc2-aefb-410a-99f0-3adb0fefadc3 by vincentmele,
  submitted 2026-12-31 02:43 UTC, accepted 2026-12-31 02:45 UTC.
Statement by vincentmele, published 2026-12-31 02:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_extend`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P262AB1E
open LarsenShiftedCarmichael

private lemma natAbs_ne_zero (a : ℤ) (ha : a = 1 ∨ a = -1) {p : ℕ} (hp : p.Prime) : ((p : ℤ) - a).natAbs ≠ 0 := by
  have := hp.two_le
  rcases ha with rfl | rfl <;> omega

private lemma lam_dvd_iff (a : ℤ) (M L : ℕ) :
    lambdaA a M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, ((p : ℤ) - a).natAbs ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    exact ⟨fun h => ⟨fun h1 => absurd h1 hM, h⟩, fun h => h.2⟩

private lemma lam_even (a : ℤ) (ha : a = 1 ∨ a = -1) {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA a n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
    have h2 : 2 ∣ ((p : ℤ) - a).natAbs := by rcases ha with rfl | rfl <;> omega
    exact h2.trans (((lam_dvd_iff a n _).1 dvd_rfl).2 p hpf)

private lemma lam_mul (a : ℤ) (ha : a = 1 ∨ a = -1) {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    lambdaA a (x * y) = Nat.lcm (lambdaA a x) (lambdaA a y) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hxy : Odd (x * y) := hx.mul hy
  apply Nat.dvd_antisymm
  · refine (lam_dvd_iff a _ _).2 ⟨fun h => ?_, fun p hp => ?_⟩
    · have : x = 1 := Nat.eq_one_of_mul_eq_one_right h
      subst this
      exact (lam_even a ha hx).trans (Nat.dvd_lcm_left _ _)
    · rw [Nat.primeFactors_mul hx0 hy0, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (((lam_dvd_iff a x _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_left _ _)
      · exact (((lam_dvd_iff a y _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · refine (lam_dvd_iff a _ _).2 ⟨fun _ => lam_even a ha hxy, fun p hp => ?_⟩
      exact ((lam_dvd_iff a _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul hx0 hy0]; exact Finset.mem_union_left _ hp)
    · refine (lam_dvd_iff a _ _).2 ⟨fun _ => lam_even a ha hxy, fun p hp => ?_⟩
      exact ((lam_dvd_iff a _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul hx0 hy0]; exact Finset.mem_union_right _ hp)

private lemma lam_pos (a : ℤ) (ha : a = 1 ∨ a = -1) (M : ℕ) : 0 < lambdaA a M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    exact natAbs_ne_zero a ha (Nat.prime_of_mem_primeFactors hp) hp0

private lemma lam_prime (a : ℤ) {p : ℕ} (hp : p.Prime) : lambdaA a p = ((p : ℤ) - a).natAbs := by
  unfold lambdaA
  rw [if_neg hp.ne_one, Nat.Prime.primeFactors hp, Finset.lcm_singleton]
  simp only [normalize_eq]

private lemma lam_dvd_prod (a : ℤ) {g : ℕ} (hg : g ≠ 1) :
    lambdaA a g ∣ ∏ ℓ ∈ g.primeFactors, ((ℓ : ℤ) - a).natAbs := by
  refine (lam_dvd_iff a g _).2 ⟨fun h => absurd h hg, fun ℓ hℓ => ?_⟩
  exact Finset.dvd_prod_of_mem (fun ℓ : ℕ => ((ℓ : ℤ) - a).natAbs) hℓ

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

private lemma lcm_dvd_int {a b : ℕ} {x : ℤ} (ha : (a : ℤ) ∣ x) (hb : (b : ℤ) ∣ x) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ x :=
  Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 ha) (Int.natCast_dvd.1 hb))

private lemma igcd (b : ℤ) (n : ℕ) : Int.gcd b n = Nat.gcd b.natAbs n := by
  unfold Int.gcd; rw [Int.natAbs_natCast]

end P262AB1E

open LarsenShiftedCarmichael P262AB1E in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_extend (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hC1 : Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
      Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1)
    (hC2 : ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b)
    (p : ℕ) (hp : p.Prime) (hpm : m + b.natAbs + 1 < p)
    (hpg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r m * b.natAbs → ¬ (ℓ : ℤ) ∣ (p : ℤ) - a)
    (hpr : ((Nat.gcd m ((p : ℤ) - a).natAbs : ℕ) : ℤ) ∣ r - b) :
    ∃ r₁ : ℤ, r₁ ≡ r [ZMOD m] ∧ r₁ ≡ 0 [ZMOD p] ∧
      Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      lambdaA a (p * Int.gcd r m) = Nat.lcm (lambdaA a (Int.gcd r m)) ((p : ℤ) - a).natAbs ∧
      (Odd (Int.gcd r₁ ((p * m : ℕ) : ℤ)) ∧ Squarefree (Int.gcd r₁ ((p * m : ℕ) : ℤ)) ∧
        Int.gcd b (Int.gcd r₁ ((p * m : ℕ) : ℤ)) = 1 ∧
        Nat.Coprime (Int.gcd r₁ ((p * m : ℕ) : ℤ)) (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) ∧
        Int.gcd b (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) = 1) ∧
      ((Nat.gcd (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) (p * m) : ℕ) : ℤ) ∣ r₁ - b := by
  set g := Int.gcd r m with hg
  obtain ⟨hgodd, hGsq, hbg, hglam, hblam⟩ := hC1
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hgle : g ≤ m := Nat.le_of_dvd hm hgm
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 hb0
  set N : ℕ := ((p : ℤ) - a).natAbs with hN
  have hp3 : 3 < p := by omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpm' : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
    have := Nat.le_of_dvd hm h; omega)
  have hpg' : Nat.Coprime p g := Nat.Coprime.coprime_dvd_right hgm hpm'
  have hpb : Nat.Coprime p b.natAbs := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
    have := Nat.le_of_dvd hbn h; omega)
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
  have hlam1 : lambdaA a (p * g) = Nat.lcm (lambdaA a g) N := by
    rw [lam_mul a ha hpodd hgodd, lam_prime a hp, Nat.lcm_comm]
  have hpl : Nat.Coprime p (lambdaA a g) := by
    by_cases hg1 : g = 1
    · have h2 : lambdaA a g = 2 := by rw [hg1]; simp [lambdaA]
      rw [h2]; exact Nat.coprime_two_right.2 hpodd
    · refine Nat.Coprime.coprime_dvd_right (lam_dvd_prod a hg1) ?_
      refine Nat.Coprime.prod_right (fun ℓ hℓ => ?_)
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => ?_)
      have hℓg := Nat.le_of_dvd hgpos (Nat.dvd_of_mem_primeFactors hℓ)
      have hℓ0 := natAbs_ne_zero a ha (Nat.prime_of_mem_primeFactors hℓ)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hℓ0) h
      rcases ha with rfl | rfl <;> omega
  have hgN : Nat.Coprime g N := Nat.coprime_of_dvd (fun ℓ hℓ hℓg hℓN =>
    hpg ℓ hℓ (dvd_mul_of_dvd_left hℓg _) (Int.natCast_dvd.2 hℓN))
  have hbN : Nat.Coprime b.natAbs N := Nat.coprime_of_dvd (fun ℓ hℓ hℓb hℓN =>
    hpg ℓ hℓ (dvd_mul_of_dvd_right hℓb _) (Int.natCast_dvd.2 hℓN))
  have hpN : Nat.Coprime p N := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => ?_)
    rcases ha with rfl | rfl
    · have hN' : N = p - 1 := by omega
      have : p ≤ N := Nat.le_of_dvd (by omega) h
      omega
    · have hN' : N = p + 1 := by omega
      rw [hN'] at h
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h
      exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hbg' : Nat.Coprime b.natAbs g := by have h := hbg; rw [igcd] at h; exact h
  have hbl' : Nat.Coprime b.natAbs (lambdaA a g) := by have h := hblam; rw [igcd] at h; exact h
  have hpL : Nat.Coprime p (Nat.lcm (lambdaA a g) N) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right hpl hpN)
  have hpgL : Nat.Coprime (p * g) (Nat.lcm (lambdaA a g) N) := by
    refine Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right ?_ ?_)
    · exact Nat.Coprime.mul hpl hglam
    · exact Nat.Coprime.mul hpN hgN
  have hbL : Nat.Coprime b.natAbs (Nat.lcm (lambdaA a g) N) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right hbl' hbN)
  refine ⟨r₁, hr₁m, hr₁p, hgcd, hlam1, ?_, ?_⟩
  · rw [hgcd, hlam1]
    refine ⟨hpodd.mul hgodd, hsqpg, ?_, hpgL, ?_⟩
    · rw [igcd]; exact Nat.Coprime.mul_right hpb.symm hbg'
    · rw [igcd]; exact hbL
  · rw [hgcd, hlam1]
    have e : Nat.gcd (Nat.lcm (lambdaA a g) N) (p * m) = Nat.gcd (Nat.lcm (lambdaA a g) N) m :=
      Nat.Coprime.gcd_mul_left_cancel_right m hpL
    rw [e, gcd_lcm_distrib _ _ _ (lam_pos a ha g).ne' (by rw [hN]; exact natAbs_ne_zero a ha hp) hm.ne']
    have h1 : ((Nat.gcd (lambdaA a g) m : ℕ) : ℤ) ∣ r - b := hC2
    have h2 : ((Nat.gcd N m : ℕ) : ℤ) ∣ r - b := by rw [Nat.gcd_comm]; exact hpr
    have h3 := lcm_dvd_int h1 h2
    have hDm : (((Nat.lcm (Nat.gcd (lambdaA a g) m) (Nat.gcd N m) : ℕ)) : ℤ) ∣ (m : ℤ) := by
      exact_mod_cast Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have h4 := hDm.trans (Int.modEq_iff_dvd.1 hr₁m.symm)
    have e2 : r₁ - b = (r - b) + (r₁ - r) := by ring
    rw [e2]
    exact dvd_add h3 h4
