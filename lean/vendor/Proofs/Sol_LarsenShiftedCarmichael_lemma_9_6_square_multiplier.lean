/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_6_square_multiplier`, Prove2Me theorem b69bca40-8270-5ae8-a91c-641eec10669e
  https://prove2.me/theorems/b69bca40-8270-5ae8-a91c-641eec10669e
Submission 149ddbed-985e-4736-a642-75be927af429 by vincentmele,
  submitted 2026-12-29 23:09 UTC, accepted 2026-12-29 23:37 UTC.
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_6_square_multiplier`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_4_residues
import Theorems.Thm_LarsenShiftedCarmichael_p246y_primes
import Theorems.Thm_LarsenShiftedCarmichael_p246y_class
import Theorems.Thm_LarsenShiftedCarmichael_p246y_lastprime
import Theorems.Thm_LarsenShiftedCarmichael_p246y_verify

namespace P257H7

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hxy
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs x hx) (hs y hy)).2 hxy)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

private lemma half_modEq (W pk c : ℕ) (hW2 : 2 ∣ W) (hpk : pk % 2 = 1) (hc : c % 2 = 1) (h : pk ≡ c [MOD W]) :
    (pk - 1) / 2 ≡ (c - 1) / 2 [MOD W / 2] := by
  obtain ⟨w, rfl⟩ := hW2
  have hw : 2 * w / 2 = w := by omega
  rw [hw]
  have h1 : (2 * w : ℤ) ∣ (c : ℤ) - pk := Int.modEq_iff_dvd.1 ((Int.natCast_modEq_iff).2 h)
  obtain ⟨t, ht⟩ := h1
  have e1 : (2 * ((pk - 1) / 2) + 1 : ℕ) = pk := by omega
  have e2 : (2 * ((c - 1) / 2) + 1 : ℕ) = c := by omega
  have e1' : (pk : ℤ) = 2 * (((pk - 1) / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast e1.symm
  have e2' : (c : ℤ) = 2 * (((c - 1) / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast e2.symm
  have h3 : (w : ℤ) ∣ ((c - 1) / 2 : ℕ) - (((pk - 1) / 2 : ℕ) : ℤ) := by
    refine ⟨t, ?_⟩
    have : (2 : ℤ) * ((((c - 1) / 2 : ℕ) : ℤ) - (((pk - 1) / 2 : ℕ) : ℤ)) = 2 * (w * t) := by
      rw [← mul_assoc]
      push_cast at ht
      linarith
    linarith
  have := Int.modEq_iff_dvd.2 h3
  exact (Int.natCast_modEq_iff).1 this

end P257H7

open LarsenShiftedCarmichael P257H7 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_6_square_multiplier (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ PlusMinusOne12 n) (g : ℕ) (hg : 0 < g) (hgodd : Odd g)
    (hgsq : Squarefree g) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) := by
  obtain ⟨k, hk, as, has, hprod⟩ := lemma_9_4_residues q hq a ha (by
    obtain ⟨n, hn, h⟩ := h12; exact ⟨n, hn, h⟩)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  set as' : ℕ → ℤ := fun i => if h : i < n + 1 then as ⟨i, h⟩ else 0 with has'def
  have has' : ∀ i < n, Int.gcd (as' i) (Nat.lcm q 4) = 1 ∧ as' i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as' i - 1 := by
    intro i hi
    simp only [has'def, dif_pos (by omega : i < n + 1)]
    exact has ⟨i, by omega⟩
  obtain ⟨S, hcard, hS, hmodS⟩ := p246y_primes q g hq hgodd n as' has'
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨p₀, hp₀⟩ := hSne
  have hlast := has ⟨n, by omega⟩
  set alast : ℤ := as ⟨n, by omega⟩ with halast
  have hbounds : ∀ p ∈ S, 3 < p ∧ q < p ∧ g < p := by
    intro p hp
    have h := (hS p hp).2.2.1
    exact ⟨lt_of_le_of_lt (le_max_left _ _) h,
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h,
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h⟩
  have hS5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g := by
    intro p hp
    have hb := hbounds p hp
    have h4 := (hS p hp).2.1
    refine ⟨(hS p hp).1, by omega, fun hd => ?_, fun hd => ?_⟩
    · have := Nat.le_of_dvd hq hd; omega
    · have := Nat.le_of_dvd hg hd; omega
  set X : ℕ := 3 * q * g * ∏ p' ∈ S, p' with hX
  have hMpos : ∀ p ∈ S, 0 < (p - 1) / 2 := by
    intro p hp
    have := (hS5 p hp).2.1; omega
  set L : Finset ℕ := (∏ p ∈ S, (p - 1) / 2).primeFactors with hLdef
  have hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p := by
    intro ℓ hℓ
    rw [hLdef, Nat.mem_primeFactors] at hℓ
    obtain ⟨hℓp, hℓd, -⟩ := hℓ
    obtain ⟨p, hpS, hℓM⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).1 hℓd
    have hnot : ¬ ℓ ∣ X := by
      intro hX'
      have hcop : Nat.Coprime ℓ X := Nat.Coprime.coprime_dvd_left hℓM (hS p hpS).2.2.2
      have := (Nat.Prime.coprime_iff_not_dvd hℓp).1 hcop
      exact this hX'
    have hodd : ¬ 2 ∣ (p - 1) / 2 := by have := (hS p hpS).2.1; omega
    have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact hodd hℓM
    have hℓ3 : ℓ ≠ 3 := by
      rintro rfl; exact hnot (Dvd.intro (q * g * ∏ p' ∈ S, p') (by rw [hX]; ring))
    have hℓ4 : ℓ ≠ 4 := by rintro rfl; norm_num at hℓp
    have h2 := hℓp.two_le
    refine ⟨hℓp, by omega, fun h => hnot ?_, fun h => hnot ?_, fun p' hp' e => hnot ?_⟩
    · exact dvd_trans h (Dvd.intro (3 * g * ∏ p' ∈ S, p') (by rw [hX]; ring))
    · exact dvd_trans h (Dvd.intro (3 * q * ∏ p' ∈ S, p') (by rw [hX]; ring))
    · subst e
      exact dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp')
        (Dvd.intro (3 * q * g) (by rw [hX]; ring))
  obtain ⟨W, c, hW, h8v, hqW, hcW, hc4, hchalf, hJc, hcmod, hLW⟩ :=
    p246y_class q g hq hgodd hgsq S ⟨p₀, hp₀⟩ hS5 L hL alast hlast.1 hlast.2.1 hlast.2.2
  set v : ℕ := g * ∏ p ∈ S, p with hv
  have hvsq : Squarefree v := by
    rw [hv, Nat.squarefree_mul_iff]
    refine ⟨?_, hgsq, squarefree_prod_primes S (fun p hp => (hS p hp).1)⟩
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hS5 p hp).1.coprime_iff_not_dvd.2 (hS5 p hp).2.2.2).symm
  have hSprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hv1 : ((v : ℕ) : ℤ) ≠ 1 := by
    intro h
    have h' : v = 1 := by exact_mod_cast h
    have : p₀ ∣ v := dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp₀) (dvd_mul_left _ _)
    rw [h'] at this
    exact (hS p₀ hp₀).1.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨pk, hpkp, hpkN, hpkW, hpkJ⟩ := p246y_lastprime ((v : ℕ) : ℤ)
    (Int.squarefree_natCast.2 hvsq) hv1 W hW h8v c hcW hc4 hchalf hJc (S.sup id + g + q + 3)
  have hvW : v ∣ W := by
    have : ((v : ℕ) : ℤ) ∣ (W : ℤ) := (dvd_mul_left _ _).trans h8v
    exact_mod_cast this
  have h8W : 8 ∣ W := by
    have : ((8 : ℕ) : ℤ) ∣ (W : ℤ) := by exact_mod_cast (dvd_mul_right (8 : ℤ) _).trans h8v
    exact_mod_cast this
  have hpk4 : pk % 4 = 3 := by
    have h : pk ≡ c [MOD 4] := Nat.ModEq.of_dvd (dvd_trans (by norm_num) h8W) hpkW
    have : pk % 4 = c % 4 := h
    omega
  have hpkS : ∀ p ∈ S, p < pk := by
    intro p hp
    have h1 : p ≤ S.sup id := Finset.le_sup (f := id) hp
    omega
  have hpkg : g < pk := by omega
  have hpkq : q < pk := by omega
  have hpknot : pk ∉ S := fun h => by have := hpkS pk h; omega
  -- coprimality of M_pk with W
  have hMW : Nat.Coprime ((pk - 1) / 2) W := by
    have hh := half_modEq W pk c (dvd_trans (by norm_num) h8W) (by omega) (by omega) hpkW
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓM hℓW
    have hodd : ¬ 2 ∣ (pk - 1) / 2 := by omega
    have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact hodd hℓM
    have hℓW2 : ℓ ∣ W / 2 := by
      have : ℓ ∣ 2 * (W / 2) := by
        have : 2 * (W / 2) = W := Nat.mul_div_cancel' (dvd_trans (by norm_num) h8W)
        rw [this]; exact hℓW
      rcases (Nat.Prime.dvd_mul hℓ).1 this with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h) hℓ2
      · exact h
    have hℓn : ℓ ∣ (c - 1) / 2 := by
      have h1 : (pk - 1) / 2 ≡ (c - 1) / 2 [MOD ℓ] := Nat.ModEq.of_dvd hℓW2 hh
      have h2 : (pk - 1) / 2 ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).2 hℓM
      exact (Nat.modEq_zero_iff_dvd).1 (h1.symm.trans h2)
    have h := Nat.dvd_gcd hℓn hℓW2
    rw [Nat.Coprime.gcd_eq_one hchalf] at h
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 h)
  have hcopS6 : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p') := by
    intro p hp
    exact Nat.Coprime.coprime_dvd_right (Dvd.intro 3 (by rw [hX]; ring)) (hS p hp).2.2.2
  have hcopk6 : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p') := by
    have e : q * g * ∏ p' ∈ S, p' = q * v := by rw [hv]; ring
    rw [e]
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hqW hMW) (Nat.Coprime.coprime_dvd_right hvW hMW)
  -- the congruence modulo q
  have hmod6 : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q] := by
    have h1 : (pk : ℤ) ≡ (c : ℤ) [ZMOD q] :=
      Int.ModEq.of_dvd (by exact_mod_cast hqW) ((Int.natCast_modEq_iff).2 hpkW)
    have h2 : (pk : ℤ) ≡ alast [ZMOD q] := h1.trans hcmod
    have h3 : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ alast * ∏ i ∈ Finset.range n, as' i [ZMOD q] := by
      rw [Nat.cast_mul]
      exact Int.ModEq.mul h2 hmodS
    have h4 : (∏ i : Fin (n + 1), as i) = (∏ i ∈ Finset.range n, as' i) * alast := by
      have : (∏ i : Fin (n + 1), as i) = ∏ i : Fin (n + 1), as' (i : ℕ) := by
        apply Finset.prod_congr rfl
        intro i _
        show as i = as' (i : ℕ)
        simp only [has'def]
        rw [dif_pos i.2]
      rw [this, Fin.prod_univ_eq_prod_range as' (n + 1), Finset.prod_range_succ]
      simp [has'def, halast]
    rw [h4] at hprod
    rw [mul_comm alast] at h3
    exact h3.trans hprod
  -- the quadratic condition
  have hsq6 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1 := by
    intro ℓ hℓ hdvd
    have hZ : ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) = (pk : ℤ) * ((v : ℕ) : ℤ) := by
      rw [hv]; push_cast; ring
    rw [hZ, jacobiSym.mul_left]
    rw [Finset.prod_insert hpknot] at hdvd
    rcases (Nat.Prime.dvd_mul hℓ).1 hdvd with h | h
    · -- ℓ divides (pk - 1) / 2
      have hv1' := hpkJ ℓ hℓ h
      have hpk1 : (pk : ℤ) ≡ 1 [ZMOD ℓ] := by
        have hd : ℓ ∣ pk - 1 := h.trans (Nat.div_dvd_of_dvd (by omega))
        have : 1 ≡ pk [MOD ℓ] := (Nat.modEq_iff_dvd' (by omega)).2 hd
        exact ((Int.natCast_modEq_iff (a := 1) (b := pk) (n := ℓ)).2 this).symm
      have : jacobiSym (pk : ℤ) ℓ = 1 := by
        rw [jacobiSym.mod_left' hpk1]; simp
      rw [this, hv1']; norm_num
    · -- ℓ divides some (p - 1) / 2 with p in S, so ℓ ∈ L
      have hℓL : ℓ ∈ L := by
        rw [hLdef, Nat.mem_primeFactors]
        exact ⟨hℓ, h, (Finset.prod_pos hMpos).ne'⟩
      obtain ⟨hℓW, hJcℓ⟩ := hLW ℓ hℓL
      have hpkc : (pk : ℤ) ≡ (c : ℤ) [ZMOD ℓ] :=
        (Int.natCast_modEq_iff).2 (Nat.ModEq.of_dvd hℓW hpkW)
      have hJpk : jacobiSym (pk : ℤ) ℓ = jacobiSym ((v : ℕ) : ℤ) ℓ := by
        rw [jacobiSym.mod_left' hpkc, hJcℓ]
      rw [hJpk, ← sq]
      apply jacobiSym.sq_one
      have hℓv : ¬ ℓ ∣ v := by
        intro hd
        obtain ⟨hℓp, -, -, hℓg, hℓS⟩ := hL ℓ hℓL
        rw [hv] at hd
        rcases (Nat.Prime.dvd_mul hℓp).1 hd with h' | h'
        · exact hℓg h'
        · obtain ⟨p, hpS, hdp⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).1 h'
          exact hℓS p hpS ((Nat.prime_dvd_prime_iff_eq hℓp (hS p hpS).1).1 hdp)
      have : Nat.Coprime v ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓv).symm
      simpa [Int.gcd_natCast_natCast] using this
  exact p246y_verify q g hq hgodd a ha S ⟨p₀, hp₀⟩ pk
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hbounds p hp).2.2, hpkS p hp⟩)
    ⟨hpkp, hpk4, hpkg⟩ hcopS6 hcopk6 hmod6 hsq6
