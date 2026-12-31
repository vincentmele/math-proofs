/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_sum_chars`, Prove2Me theorem 958d508f-4802-592f-bd86-2c96efa4fbbb
  https://prove2.me/theorems/958d508f-4802-592f-bd86-2c96efa4fbbb
Submission 3ab2fb1e-f825-4213-bab1-8a8d3c1493db by vincentmele,
  submitted 2026-12-28 01:14 UTC, accepted 2026-12-28 01:15 UTC.
Statement by vincentmele, published 2026-12-28 01:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_sum_chars`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

/-- `2^T` does not divide the Carmichael function of `q` when no prime factor of the odd number `q` is `≡ 1 (mod 2^T)`. -/
private lemma p246c_not_dvd_carmichael (T q : ℕ) (hT0 : 0 < T) (hq : Odd q)
    (hT : ∀ ℓ ∈ q.primeFactors, ¬ ℓ ≡ 1 [MOD 2 ^ T]) : ¬ 2 ^ T ∣ ArithmeticFunction.carmichael q := by
  have hq0 : q ≠ 0 := hq.pos.ne'
  have : NeZero q := ⟨hq0⟩
  rw [ArithmeticFunction.carmichael_factorization q]
  have hpf : ∀ p ∈ q.primeFactors, p.Prime ∧ p ≠ 2 ∧
      ArithmeticFunction.carmichael (p ^ q.factorization p) = p ^ (q.factorization p - 1) * (p - 1) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hq) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
    refine ⟨hpp, hp2, ?_⟩
    rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hpp hp2,
      Nat.totient_prime_pow hpp (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by simpa using hp)))]
  have hf : ∀ p ∈ q.primeFactors, ArithmeticFunction.carmichael (p ^ q.factorization p) ≠ 0 := by
    intro p hp
    obtain ⟨hpp, -, h⟩ := hpf p hp
    rw [h]
    exact Nat.mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega)
  intro hd
  have hne : (q.primeFactors.lcm fun p => ArithmeticFunction.carmichael (p ^ q.factorization p)) ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, h⟩ := h0
    exact hf p hp h
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hne).1 hd
  rw [Finset.factorization_lcm hf] at hle
  obtain ⟨p, hp, hp'⟩ := (Finset.le_sup_iff (by simpa using hT0)).1 hle
  obtain ⟨hpp, hp2, h⟩ := hpf p hp
  have hdvd : 2 ^ T ∣ ArithmeticFunction.carmichael (p ^ q.factorization p) :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (hf p hp)).2 hp'
  rw [h] at hdvd
  have hcop : Nat.Coprime (2 ^ T) (p ^ (q.factorization p - 1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hpp).2 (Ne.symm hp2))
  have h1 : 2 ^ T ∣ p - 1 := hcop.dvd_of_dvd_mul_left hdvd
  exact hT p hp ((Nat.modEq_iff_dvd' hpp.one_le).2 h1).symm

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_sum_chars (T q : ℕ) (hq : Odd q) (hT : ∀ ℓ ∈ q.primeFactors, ¬ ℓ ≡ 1 [MOD 2 ^ T])
    (g : ZMod q) (hg : IsUnit g) (hord : Even (orderOf g)) :
    ∑ χ ∈ chars2T T q, χ g = -1 := by
  classical
  have hq0 : q ≠ 0 := hq.pos.ne'
  have hNe : NeZero q := ⟨hq0⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT0
  · exfalso
    have hpf : q.primeFactors = ∅ := by
      ext ℓ
      simp only [Finset.notMem_empty, iff_false]
      intro hℓ
      exact hT ℓ hℓ (by simp [Nat.ModEq, Nat.mod_one])
    have hq1 : q = 1 := by
      rcases Nat.primeFactors_eq_empty.1 hpf with h | h
      · exact absurd h hq0
      · exact h
    subst hq1
    have : orderOf g = 1 := by rw [Subsingleton.elim g 1]; exact orderOf_one
    rw [this] at hord
    exact Nat.not_even_one hord
  let u : (ZMod q)ˣ := hg.unit
  have hu : (u : ZMod q) = g := hg.unit_spec
  have hordu : Even (orderOf u) := by rw [← orderOf_units, hu]; exact hord
  have key : ∃ ψ : DirichletCharacter ℂ q, ψ ^ (2 ^ T) = 1 ∧ ψ g ≠ 1 := by
    have hcne : ArithmeticFunction.carmichael q ≠ 0 := by
      intro h0
      have := ArithmeticFunction.carmichael_dvd_totient q
      rw [h0] at this
      exact (Nat.totient_pos.2 hq.pos).ne' (Nat.eq_zero_of_zero_dvd this)
    obtain ⟨v, L', hL', hvL⟩ := Nat.exists_eq_two_pow_mul_odd hcne
    have hv : v < T := by
      by_contra h
      push_neg at h
      exact p246c_not_dvd_carmichael T q hT0 hq hT (hvL ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 h) L')
    obtain ⟨s, m, hm, ho⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos u).ne'
    have hs : s ≠ 0 := by
      rintro rfl
      rw [ho] at hordu
      exact (Nat.not_even_iff_odd.2 (by simpa using hm)) hordu
    have hh : (u ^ m : (ZMod q)ˣ) ≠ 1 := by
      intro h1
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [ho] at h2
      have h3 := Nat.le_of_dvd hm.pos h2
      have h4 : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hs)
      nlinarith [hm.pos]
    have hne1 : ((u ^ m : (ZMod q)ˣ) : ZMod q) ≠ 1 := by
      intro h1
      exact hh (Units.ext (by simpa using h1))
    obtain ⟨χ', hχ'⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity (R := ℂ) hne1
    refine ⟨χ' ^ L', ?_, ?_⟩
    · have hn : L' * 2 ^ T ≠ 0 := Nat.mul_ne_zero hL'.pos.ne' (by positivity)
      rw [← pow_mul]
      refine MulChar.ext' fun a => ?_
      rw [MulChar.pow_apply' _ hn]
      by_cases ha : IsUnit a
      · obtain ⟨x, rfl⟩ := ha
        rw [MulChar.one_apply_coe]
        have hx : x ^ ArithmeticFunction.carmichael q = 1 := ArithmeticFunction.pow_carmichael (n := q) x
        have hexp : L' * 2 ^ T = ArithmeticFunction.carmichael q * 2 ^ (T - v) := by
          rw [hvL]
          have : T = v + (T - v) := by omega
          calc L' * 2 ^ T = L' * 2 ^ (v + (T - v)) := by rw [← this]
            _ = 2 ^ v * L' * 2 ^ (T - v) := by rw [pow_add]; ring
        have h1 : χ' (x : ZMod q) ^ ArithmeticFunction.carmichael q = 1 := by
          rw [← map_pow, ← Units.val_pow_eq_pow_val, hx]
          simp
        rw [hexp, pow_mul, h1, one_pow]
      · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, zero_pow hn]
    · intro h1
      rw [MulChar.pow_apply' _ hL'.pos.ne'] at h1
      have hgm : χ' ((u ^ m : (ZMod q)ˣ) : ZMod q) = χ' g ^ m := by
        rw [Units.val_pow_eq_pow_val, hu, map_pow]
      have e1 : χ' ((u ^ m : (ZMod q)ˣ) : ZMod q) ^ L' = 1 := by
        rw [hgm, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
      have e2 : χ' ((u ^ m : (ZMod q)ˣ) : ZMod q) ^ (2 ^ s) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ho, pow_orderOf_eq_one]
        simp
      have e3 : χ' ((u ^ m : (ZMod q)ˣ) : ZMod q) ^ Nat.gcd L' (2 ^ s) = 1 := pow_gcd_eq_one.2 ⟨e1, e2⟩
      have hcop : Nat.gcd L' (2 ^ s) = 1 := Nat.Coprime.pow_right s (Nat.coprime_two_right.2 hL')
      rw [hcop, pow_one] at e3
      exact hχ' e3
  obtain ⟨ψ, hψN, hψg⟩ := key
  set F : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun χ => χ ^ (2 ^ T) = 1) with hF
  have hmemF : ∀ χ, χ ∈ F ↔ χ ^ (2 ^ T) = 1 := by
    intro χ
    simp [hF]
  have hsum : ∑ χ ∈ F, χ g = 0 := by
    have h1 : ψ g * ∑ χ ∈ F, χ g = ∑ χ ∈ F, χ g := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun χ => ψ * χ) (fun χ => ψ⁻¹ * χ) ?_ ?_ ?_ ?_ ?_
      · intro χ hχ
        rw [hmemF] at hχ ⊢
        rw [mul_pow, hψN, hχ, one_mul]
      · intro χ hχ
        rw [hmemF] at hχ ⊢
        rw [mul_pow, inv_pow, hψN, hχ]
        simp
      · intro χ _
        simp
      · intro χ _
        simp
      · intro χ _
        rw [MulChar.coeToFun_mul]
        rfl
    have h2 : (ψ g - 1) * ∑ χ ∈ F, χ g = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hψg)
  have hc : chars2T T q = F.erase 1 := by
    ext χ
    simp only [chars2T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hmemF]
  have h1F : (1 : DirichletCharacter ℂ q) ∈ F := by rw [hmemF]; simp
  have := Finset.sum_erase_add F (fun χ => χ g) h1F
  rw [hc]
  have h1g : (1 : DirichletCharacter ℂ q) g = 1 := MulChar.one_apply hg
  simp only [h1g, hsum] at this
  linear_combination this
