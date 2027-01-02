/-
  Stage 2b of the existence chain (1 Jan 2027): the forward direction of Lemma 7.8 of the paper (a real character `χ`, `G` any
  positive integer, hypothesis (R★)), in Lean-native terms (no definitions of the statement file), from the variants of
  `PWExist2b78Aux.lean` and paper 242's accepted `p246y_lastprime` (Lemma 9.5 of [Mel] with even `v`).
  The proof is the proof of 242's `lemma_9_6_square_multiplier` (Steps 1-5 of the paper, Lemma 7.8) with the changes named in
  the README of stage 2b: `g := sqf(G)` (squarefree, maybe even), `G = s² g`, the units `a_i` of (R★) (any `k ≥ 2`),
  the individual congruences `p_i ≡ a_i`, `χ(p_i) = χ(a_i) = 1`, and the primes of `G` in the modulus `W`.
  States no theorem of the paper; helper for `PWExist2b78.lean`.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246y_lastprime
import PWExist2b78Aux

open LarsenShiftedCarmichael

namespace PW.Two

private lemma squarefree_prod_primes' (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hxy
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs x hx) (hs y hy)).2 hxy)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

private lemma half_modEq' (W pk c : ℕ) (hW2 : 2 ∣ W) (hpk : pk % 2 = 1) (hc : c % 2 = 1) (h : pk ≡ c [MOD W]) :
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

theorem main78 (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ) (hq : 0 < q) (h4q : 4 ∣ q)
    (hα : Int.gcd α q = 1) (hG : 0 < G) (k : ℕ) (hk : 2 ≤ k) (u : Fin k → ℤ)
    (hu : ∀ i, Int.gcd (u i) q = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u i ≡ 1 [ZMOD ℓ]))
    (hχ : ∀ i, χ ((u i : ℤ) : ZMod q) = 1) (hprod : ∏ i, u i ≡ α [ZMOD q]) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ G ∧ χ ((p : ℕ) : ZMod q) = 1) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (G * P) ∧
      (α : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((G * P : ℕ) : ZMod (carLam P / 2))) := by
  obtain ⟨g, s, hGsg, hgsq⟩ := Nat.sq_mul_squarefree G
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hGsg; omega
    · exact h
  have hgG : g ∣ G := ⟨s ^ 2, by rw [← hGsg]; ring⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hcond : ∀ i : Fin (n + 1), Int.gcd (u i) (Nat.lcm q 4) = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ u i - 1 := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hu i
    refine ⟨by rw [Nat.lcm_eq_left h4q]; exact h1, h2, fun ℓ hℓ hℓ2 hd => ?_⟩
    apply h3 ℓ (Nat.prime_of_mem_primeFactors hℓ) hℓ2 (Nat.dvd_of_mem_primeFactors hℓ)
    refine Int.modEq_iff_dvd.2 ?_
    have := dvd_neg.2 hd
    simpa using this
  set as' : ℕ → ℤ := fun i => if h : i < n + 1 then u ⟨i, h⟩ else 0 with has'def
  have has' : ∀ i < n, Int.gcd (as' i) (Nat.lcm q 4) = 1 ∧ as' i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as' i - 1 := by
    intro i hi
    simp only [has'def, dif_pos (by omega : i < n + 1)]
    exact hcond ⟨i, by omega⟩
  obtain ⟨S, hcard, hS, hmodS, hSi⟩ := PW.Two.primes q G hq hG n as' has'
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨p₀, hp₀⟩ := hSne
  have hlast := hcond ⟨n, by omega⟩
  set alast : ℤ := u ⟨n, by omega⟩ with halast
  have hbounds : ∀ p ∈ S, 3 < p ∧ q < p ∧ G < p := by
    intro p hp
    have h := (hS p hp).2.2.1
    exact ⟨lt_of_le_of_lt (le_max_left _ _) h,
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h,
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h⟩
  have hS5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ G := by
    intro p hp
    have hb := hbounds p hp
    have h4 := (hS p hp).2.1
    refine ⟨(hS p hp).1, by omega, fun hd => ?_, fun hd => ?_⟩
    · have := Nat.le_of_dvd hq hd; omega
    · have := Nat.le_of_dvd hG hd; omega
  have hS5g : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g := fun p hp =>
    ⟨(hS5 p hp).1, (hS5 p hp).2.1, (hS5 p hp).2.2.1, fun hd => (hS5 p hp).2.2.2 (hd.trans hgG)⟩
  set X : ℕ := 3 * q * G * ∏ p' ∈ S, p' with hX
  have hMpos : ∀ p ∈ S, 0 < (p - 1) / 2 := by
    intro p hp
    have := (hS5 p hp).2.1; omega
  set L : Finset ℕ := (∏ p ∈ S, (p - 1) / 2).primeFactors with hLdef
  have hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ G ∧ ∀ p ∈ S, ℓ ≠ p := by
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
      rintro rfl; exact hnot (Dvd.intro (q * G * ∏ p' ∈ S, p') (by rw [hX]; ring))
    have hℓ4 : ℓ ≠ 4 := by rintro rfl; norm_num at hℓp
    have h2 := hℓp.two_le
    refine ⟨hℓp, by omega, fun h => hnot ?_, fun h => hnot ?_, fun p' hp' e => hnot ?_⟩
    · exact dvd_trans h (Dvd.intro (3 * G * ∏ p' ∈ S, p') (by rw [hX]; ring))
    · exact dvd_trans h (Dvd.intro (3 * q * ∏ p' ∈ S, p') (by rw [hX]; ring))
    · subst e
      exact dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp')
        (Dvd.intro (3 * q * G) (by rw [hX]; ring))
  have hL' : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p := fun ℓ hℓ =>
    ⟨(hL ℓ hℓ).1, (hL ℓ hℓ).2.1, (hL ℓ hℓ).2.2.1, fun hd => (hL ℓ hℓ).2.2.2.1 (hd.trans hgG), (hL ℓ hℓ).2.2.2.2⟩
  have hT : ∀ ℓ ∈ G.primeFactors, ℓ.Prime ∧ ∀ p ∈ S, ℓ ≠ p := by
    intro ℓ hℓ
    refine ⟨Nat.prime_of_mem_primeFactors hℓ, fun p hp e => ?_⟩
    subst e
    exact (hS5 ℓ hp).2.2.2 (Nat.dvd_of_mem_primeFactors hℓ)
  obtain ⟨W, c, hW, h8v, hqW, hcW, hc4, hchalf, hJc, hcmod, hLW, hTW⟩ :=
    PW.Two.class78 q g hq hgpos hgsq S ⟨p₀, hp₀⟩ hS5g L hL' G.primeFactors hT alast hlast.1 hlast.2.1 hlast.2.2
  set v : ℕ := g * ∏ p ∈ S, p with hv
  have hvsq : Squarefree v := by
    rw [hv, Nat.squarefree_mul_iff]
    refine ⟨?_, hgsq, squarefree_prod_primes' S (fun p hp => (hS p hp).1)⟩
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hS5g p hp).1.coprime_iff_not_dvd.2 (hS5g p hp).2.2.2).symm
  have hSprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hv1 : ((v : ℕ) : ℤ) ≠ 1 := by
    intro h
    have h' : v = 1 := by exact_mod_cast h
    have : p₀ ∣ v := dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp₀) (dvd_mul_left _ _)
    rw [h'] at this
    exact (hS p₀ hp₀).1.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨pk, hpkp, hpkN, hpkW, hpkJ⟩ := p246y_lastprime ((v : ℕ) : ℤ)
    (Int.squarefree_natCast.2 hvsq) hv1 W hW h8v c hcW hc4 hchalf hJc (S.sup id + G + q + 3)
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
  have hpkg : G < pk := by omega
  have hpkq : q < pk := by omega
  have hpknot : pk ∉ S := fun h => by have := hpkS pk h; omega
  have hMW : Nat.Coprime ((pk - 1) / 2) W := by
    have hh := half_modEq' W pk c (dvd_trans (by norm_num) h8W) (by omega) (by omega) hpkW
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
  have hcopS6 : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * G * ∏ p' ∈ S, p') := by
    intro p hp
    exact Nat.Coprime.coprime_dvd_right (Dvd.intro 3 (by rw [hX]; ring)) (hS p hp).2.2.2
  have hMG : Nat.Coprime ((pk - 1) / 2) G := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓM hℓG
    have hℓW : ℓ ∣ W := hTW ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hℓG, hG.ne'⟩)
    exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hMW hℓM hℓW)
  have hcopk6 : Nat.Coprime ((pk - 1) / 2) (q * G * ∏ p' ∈ S, p') := by
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hqW hMW) hMG) ?_
    exact Nat.Coprime.coprime_dvd_right ((dvd_mul_left _ _).trans hvW) hMW
  have hcopG : ∀ p ∈ insert pk S, Nat.Coprime ((p - 1) / 2) G := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | h
    · exact hMG
    · exact Nat.Coprime.coprime_dvd_right ((dvd_mul_left G q).trans (dvd_mul_right (q * G) _)) (hcopS6 p h)
  -- the congruence modulo q
  have hpkα : (pk : ℤ) ≡ alast [ZMOD q] := by
    have h1 : (pk : ℤ) ≡ (c : ℤ) [ZMOD q] :=
      Int.ModEq.of_dvd (by exact_mod_cast hqW) ((Int.natCast_modEq_iff).2 hpkW)
    exact h1.trans hcmod
  have hmod6 : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ α [ZMOD q] := by
    have h3 : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ alast * ∏ i ∈ Finset.range n, as' i [ZMOD q] := by
      rw [Nat.cast_mul]
      exact Int.ModEq.mul hpkα hmodS
    have h4 : (∏ i : Fin (n + 1), u i) = (∏ i ∈ Finset.range n, as' i) * alast := by
      have : (∏ i : Fin (n + 1), u i) = ∏ i : Fin (n + 1), as' (i : ℕ) := by
        apply Finset.prod_congr rfl
        intro i _
        show u i = as' (i : ℕ)
        simp only [has'def]
        rw [dif_pos i.2]
      rw [this, Fin.prod_univ_eq_prod_range as' (n + 1), Finset.prod_range_succ]
      simp [has'def, halast]
    rw [h4] at hprod
    rw [mul_comm alast] at h3
    exact h3.trans hprod
  -- the quadratic condition
  have hsq6 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((G * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1 := by
    intro ℓ hℓ hdvd
    have hℓG : ¬ ℓ ∣ G := by
      obtain ⟨p, hp, hℓp⟩ := (Prime.dvd_finset_prod_iff hℓ.prime _).1 hdvd
      intro hd
      exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (hcopG p hp) hℓp hd)
    have hs2 : jacobiSym ((s : ℤ) ^ 2) ℓ = 1 := by
      apply jacobiSym.sq_one'
      have hℓs : ¬ ℓ ∣ s := fun hd => hℓG (hd.trans ⟨s * g, by rw [← hGsg]; ring⟩)
      have : Nat.Coprime s ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓs).symm
      simpa [Int.gcd_natCast_natCast] using this
    have hZ : ((G * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) = (s : ℤ) ^ 2 * ((pk : ℤ) * ((v : ℕ) : ℤ)) := by
      rw [← hGsg, hv]; push_cast; ring
    have hmain : jacobiSym (pk : ℤ) ℓ * jacobiSym ((v : ℕ) : ℤ) ℓ = 1 := by
      rw [Finset.prod_insert hpknot] at hdvd
      rcases (Nat.Prime.dvd_mul hℓ).1 hdvd with h | h
      · have hv1' := hpkJ ℓ hℓ h
        have hpk1 : (pk : ℤ) ≡ 1 [ZMOD ℓ] := by
          have hd : ℓ ∣ pk - 1 := h.trans (Nat.div_dvd_of_dvd (by omega))
          have : 1 ≡ pk [MOD ℓ] := (Nat.modEq_iff_dvd' (by omega)).2 hd
          exact ((Int.natCast_modEq_iff (a := 1) (b := pk) (n := ℓ)).2 this).symm
        have : jacobiSym (pk : ℤ) ℓ = 1 := by
          rw [jacobiSym.mod_left' hpk1]; simp
        rw [this, hv1']; norm_num
      · have hℓL : ℓ ∈ L := by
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
          obtain ⟨hℓp, -, -, hℓg, hℓS⟩ := hL' ℓ hℓL
          rw [hv] at hd
          rcases (Nat.Prime.dvd_mul hℓp).1 hd with h' | h'
          · exact hℓg h'
          · obtain ⟨p, hpS, hdp⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).1 h'
            exact hℓS p hpS ((Nat.prime_dvd_prime_iff_eq hℓp (hS p hpS).1).1 hdp)
        have : Nat.Coprime v ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓv).symm
        simpa [Int.gcd_natCast_natCast] using this
    rw [hZ, jacobiSym.mul_left, hs2, one_mul, jacobiSym.mul_left]
    exact hmain
  obtain ⟨P, hsqf, hPodd, hcard2, hPp, hLodd, hLq, hLgP, hinv, hsqr, hPpf⟩ :=
    PW.Two.verify78 q G hq hG α hα S ⟨p₀, hp₀⟩ pk
      (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hbounds p hp).2.2, hpkS p hp⟩)
      ⟨hpkp, hpk4, hpkg⟩ hcopS6 hcopk6 hmod6 hsq6
  refine ⟨P, hsqf, hPodd, hcard2, ?_, hLodd, hLq, hLgP, hinv, hsqr⟩
  intro p hp
  refine ⟨(hPp p hp).1, (hPp p hp).2, ?_⟩
  rw [hPpf] at hp
  have hχ' : ∀ {a : ℤ} (i : Fin (n + 1)), (p : ℤ) ≡ u i [ZMOD q] → χ ((p : ℕ) : ZMod q) = 1 := by
    intro a i h
    have h1 : (((p : ℤ)) : ZMod q) = ((u i : ℤ) : ZMod q) := (ZMod.intCast_eq_intCast_iff _ _ _).2 h
    rw [Int.cast_natCast] at h1
    rw [h1]
    exact hχ i
  rcases Finset.mem_insert.1 hp with rfl | hpS
  · exact hχ' (a := 0) ⟨n, by omega⟩ hpkα
  · obtain ⟨i, hi, h⟩ := hSi p hpS
    have hi' : as' i = u ⟨i, by omega⟩ := by simp only [has'def, dif_pos (by omega : i < n + 1)]
    exact hχ' (a := 0) ⟨i, by omega⟩ (by rw [← hi']; exact h)

end PW.Two
