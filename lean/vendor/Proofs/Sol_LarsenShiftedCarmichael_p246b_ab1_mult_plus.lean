/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_mult_plus`, Prove2Me theorem a83709dd-549f-567b-b739-bd72a728be6d
  https://prove2.me/theorems/a83709dd-549f-567b-b739-bd72a728be6d
Submission 80138dfa-7e39-4f33-80f6-6a3481b0e6cf by vincentmele,
  submitted 2026-12-31 02:50 UTC, accepted 2026-12-31 02:53 UTC.
Statement by vincentmele, published 2026-12-31 02:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_plus`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_4_residues
import Theorems.Thm_LarsenShiftedCarmichael_p246y_primes
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_cls_plus
import Theorems.Thm_LarsenShiftedCarmichael_p246y_lastprime
import Theorems.Thm_LarsenShiftedCarmichael_p246y_sqmod

namespace P262AB1P
open LarsenShiftedCarmichael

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

/-- `λ₁` of a product of at least two primes is the lcm of the `p − 1`. -/
private lemma lam_eq (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hT2 : 2 ≤ T.card) :
    lambdaA 1 (∏ p ∈ T, p) = T.lcm (fun p => p - 1) := by
  have hpf : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod hT
  have hne : (∏ p ∈ T, p) ≠ 1 := by
    intro h
    have h' := congrArg Nat.primeFactors h
    rw [hpf, Nat.primeFactors_one] at h'
    rw [h'] at hT2
    simp at hT2
  unfold lambdaA
  rw [if_neg hne, hpf]
  apply Finset.lcm_congr rfl
  intro p hp
  have := (hT p hp).one_lt
  omega

private lemma natAbs_eps (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (v : ℕ) : (ε * (v : ℤ)).natAbs = v := by
  rcases hε with rfl | rfl <;> simp

private lemma gcd_eps (ε x : ℤ) (n : ℕ) (hε : ε = 1 ∨ ε = -1) : Int.gcd (ε * x) n = Int.gcd x n := by
  rcases hε with rfl | rfl <;> simp

private theorem verify (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q]) (ε : ℤ)
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym (ε * ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ)) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA 1 P / 2) ∧ Nat.Coprime (lambdaA 1 P / 2) q ∧
      Nat.Coprime (lambdaA 1 P / 2) (g * P) ∧ (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA 1 P / 2)) := by
  have hg0 : 0 < g := hgodd.pos
  have hpkS : pk ∉ S := fun h => by have := (hS pk h).2.2.2; omega
  set T := insert pk S with hT
  have hTp : ∀ p ∈ T, p.Prime ∧ p % 4 = 3 ∧ g < p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | h
    · exact hpk
    · exact ⟨(hS p h).1, (hS p h).2.1, (hS p h).2.2.1⟩
  set P : ℕ := pk * ∏ p ∈ S, p with hP
  have hPT : P = ∏ p ∈ T, p := by rw [hT, Finset.prod_insert hpkS]
  have hPpf : P.primeFactors = T := by
    rw [hPT]; exact Nat.primeFactors_prod (fun p hp => (hTp p hp).1)
  have hPodd : Odd P := by
    rw [hPT]
    exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (by have := (hTp p hp).2.1; omega))
  have hcardT : 2 ≤ T.card := by
    rw [hT, Finset.card_insert_of_notMem hpkS]
    have := hSne.card_pos; omega
  have hlam : lambdaA 1 P = T.lcm (fun p => p - 1) := by
    rw [hPT]; exact lam_eq T (fun p hp => (hTp p hp).1) hcardT
  set ML : ℕ := ∏ p ∈ T, (p - 1) / 2 with hML
  have hMLodd : Odd ML :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (by have := (hTp p hp).2.1; omega))
  have hlamdvd : lambdaA 1 P ∣ 2 * ML := by
    rw [hlam]
    apply Finset.lcm_dvd
    intro p hp
    have h2 : p - 1 = 2 * ((p - 1) / 2) := by have := (hTp p hp).2.1; omega
    rw [h2]
    exact Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun p => (p - 1) / 2) hp)
  have hlameven : 2 ∣ lambdaA 1 P := by
    obtain ⟨p, hp⟩ : T.Nonempty := ⟨pk, Finset.mem_insert_self _ _⟩
    rw [hlam]
    have h2 : 2 ∣ p - 1 := by have := (hTp p hp).2.1; omega
    exact h2.trans (Finset.dvd_lcm (f := fun p => p - 1) hp)
  obtain ⟨L', hL'⟩ := hlameven
  have hL'dvd : L' ∣ ML := by
    rw [hL'] at hlamdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hlamdvd
  have hdiv2 : lambdaA 1 P / 2 = L' := by rw [hL']; omega
  have hL'odd : Odd L' := Odd.of_dvd_nat hMLodd hL'dvd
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
      have hpos : 0 < (p - 1) / 2 := by
        have := (hTp p hp).1.two_le; have := (hTp p hp).2.1; omega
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
  · have hPa : (P : ZMod q) = (a : ZMod q) := by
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
    have hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ L' → jacobiSym (ε * ((g * P : ℕ) : ℤ)) ℓ = 1 := by
      intro ℓ hℓ hd
      exact hsq ℓ hℓ (hd.trans hL'dvd)
    exact LarsenShiftedCarmichael.p246y_sqmod L' hL'odd (ε * ((g * P : ℕ) : ℤ)) hu

private theorem main (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) (g : ℕ) (hg : 0 < g)
    (hgodd : Odd g) (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA 1 P / 2) ∧ Nat.Coprime (lambdaA 1 P / 2) q ∧
      Nat.Coprime (lambdaA 1 P / 2) (g * P) ∧ (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA 1 P / 2)) := by
  obtain ⟨k, hk, as, has, hprod⟩ := lemma_9_4_residues q hq a ha h12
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
    p246b_ab1_cls_plus q g hq hgodd hgsq S ⟨p₀, hp₀⟩ hS5 L hL alast hlast.1 hlast.2.1 hlast.2.2 ε hε
  set v : ℕ := g * ∏ p ∈ S, p with hv
  have hvsq : Squarefree v := by
    rw [hv, Nat.squarefree_mul_iff]
    refine ⟨?_, hgsq, squarefree_prod_primes S (fun p hp => (hS p hp).1)⟩
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hS5 p hp).1.coprime_iff_not_dvd.2 (hS5 p hp).2.2.2).symm
  have hSprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hvpos : 0 < v := Nat.mul_pos hg hSprod_pos
  have hv1 : v ≠ 1 := by
    intro h'
    have : p₀ ∣ v := dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp₀) (dvd_mul_left _ _)
    rw [h'] at this
    exact (hS p₀ hp₀).1.one_lt.ne' (Nat.dvd_one.1 this)
  have hvsq' : Squarefree (ε * (v : ℤ)) := by
    rw [← Int.squarefree_natAbs, natAbs_eps ε hε v]; exact hvsq
  have hv1' : ε * (v : ℤ) ≠ 1 := by
    rcases hε with rfl | rfl
    · intro h
      apply hv1
      have h' : (v : ℤ) = 1 := by simpa using h
      exact_mod_cast h'
    · intro h; omega
  have h8v' : 8 * (ε * (v : ℤ)) ∣ (W : ℤ) := by
    rcases hε with rfl | rfl
    · simpa using h8v
    · have : 8 * (-1 * (v : ℤ)) = -(8 * (v : ℤ)) := by ring
      rw [this, neg_dvd]; exact h8v
  obtain ⟨pk, hpkp, hpkN, hpkW, hpkJ⟩ := p246y_lastprime (ε * (v : ℤ))
    hvsq' hv1' W hW h8v' c hcW hc4 hchalf hJc (S.sup id + g + q + 3)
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
  have hpknot : pk ∉ S := fun h => by have := hpkS pk h; omega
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
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hqW hMW)
      (Nat.Coprime.coprime_dvd_right hvW hMW)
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
  have hsq6 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym (ε * ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ)) ℓ = 1 := by
    intro ℓ hℓ hdvd
    have hZ : ε * ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) = (pk : ℤ) * (ε * ((v : ℕ) : ℤ)) := by
      rw [hv]; push_cast; ring
    rw [hZ, jacobiSym.mul_left]
    rw [Finset.prod_insert hpknot] at hdvd
    rcases (Nat.Prime.dvd_mul hℓ).1 hdvd with h | h
    · have hv1'' := hpkJ ℓ hℓ h
      have hpk1 : (pk : ℤ) ≡ 1 [ZMOD ℓ] := by
        have hd : ℓ ∣ pk - 1 := h.trans (Nat.div_dvd_of_dvd (by omega))
        have : 1 ≡ pk [MOD ℓ] := (Nat.modEq_iff_dvd' (by omega)).2 hd
        exact ((Int.natCast_modEq_iff (a := 1) (b := pk) (n := ℓ)).2 this).symm
      have : jacobiSym (pk : ℤ) ℓ = 1 := by
        rw [jacobiSym.mod_left' hpk1]; simp
      rw [this, hv1'']; norm_num
    · have hℓL : ℓ ∈ L := by
        rw [hLdef, Nat.mem_primeFactors]
        exact ⟨hℓ, h, (Finset.prod_pos hMpos).ne'⟩
      obtain ⟨hℓW, hJcℓ⟩ := hLW ℓ hℓL
      have hpkc : (pk : ℤ) ≡ (c : ℤ) [ZMOD ℓ] :=
        (Int.natCast_modEq_iff).2 (Nat.ModEq.of_dvd hℓW hpkW)
      have hJpk : jacobiSym (pk : ℤ) ℓ = jacobiSym (ε * ((v : ℕ) : ℤ)) ℓ := by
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
      rw [gcd_eps ε _ _ hε]
      simpa [Int.gcd_natCast_natCast] using this
  exact verify q g hq hgodd a ha S ⟨p₀, hp₀⟩ pk
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hbounds p hp).2.2, hpkS p hp⟩)
    ⟨hpkp, hpk4, hpkg⟩ hcopS6 hcopk6 hmod6 ε hsq6

end P262AB1P

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_plus (q : ℕ) (hq : 0 < q) (A : ℤ) (hA : Int.gcd A q = 1)
    (h12 : ∃ n : ℤ, n ≡ A [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) (g : ℕ) (hg : 0 < g)
    (hgodd : Odd g) (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA 1 P / 2) ∧ Nat.Coprime (lambdaA 1 P / 2) q ∧
      Nat.Coprime (lambdaA 1 P / 2) (g * P) ∧ (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA 1 P / 2)) :=
  P262AB1P.main q hq A hA h12 g hg hgodd hgsq ε hε
