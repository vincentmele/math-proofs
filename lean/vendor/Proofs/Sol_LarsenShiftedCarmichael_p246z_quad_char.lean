/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_quad_char`, Prove2Me theorem 01c2a06f-3104-576c-b9c7-d0de1c76e510
  https://prove2.me/theorems/01c2a06f-3104-576c-b9c7-d0de1c76e510
Submission d85136c1-14df-4dbc-ae9c-ccb51883291c by vincentmele,
  submitted 2026-12-30 03:05 UTC, accepted 2026-12-30 03:07 UTC.
Statement by vincentmele, published 2026-12-30 03:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_char`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Homomorphisms `(ℤ/m)ˣ → {±1}` for odd `m` are Jacobi symbols `(·/q)` with `q ∣ m` squarefree.
Induction on `m` through `Nat.recOnPosPrimePosCoprime`. For `m = pⁿ`, `p` odd, the unit group is cyclic with a generator
`g`: if `χ g = 1` then `χ = 1 = (·/1)`; if `χ g = -1`, then `(g/p) = -1` (a non-residue exists and is a power of `g`),
and `χ (gᵏ) = (-1)ᵏ = (gᵏ/p)`. For `m = m₁ m₂` coprime, `(ℤ/m)ˣ ≃ (ℤ/m₁)ˣ × (ℤ/m₂)ˣ` by the Chinese remainder theorem,
`χ` splits as a product `χ₁ χ₂`, and `(u/q₁)(u/q₂) = (u/q₁ q₂)`.
-/

open Finset

namespace P246zQC

/-- the Jacobi symbol of the value of a unit modulo `p` is multiplicative. -/
private lemma jac_mul (n p : ℕ) (hp : p ∣ n) (hn : n ≠ 0) (u v : (ZMod n)ˣ) :
    jacobiSym (((u * v : (ZMod n)ˣ) : ZMod n).val : ℤ) p =
      jacobiSym ((u : ZMod n).val : ℤ) p * jacobiSym ((v : ZMod n).val : ℤ) p := by
  have : NeZero n := ⟨hn⟩
  rw [← jacobiSym.mul_left]
  apply jacobiSym.mod_left'
  have h1 : (((u * v : (ZMod n)ˣ) : ZMod n).val : ℤ) = (((u : ZMod n).val * (v : ZMod n).val % n : ℕ) : ℤ) := by
    rw [Units.val_mul, ZMod.val_mul]
  rw [h1]
  push_cast
  have : ((((u : ZMod n).val : ℤ) * ((v : ZMod n).val : ℤ)) % (n : ℤ)) % (p : ℤ) =
      (((u : ZMod n).val : ℤ) * ((v : ZMod n).val : ℤ)) % (p : ℤ) :=
    Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr hp)
  exact this

private lemma jac_one (n p : ℕ) (hn : n ≠ 0) (hp : p ∣ n) : jacobiSym (((1 : (ZMod n)ˣ) : ZMod n).val : ℤ) p = 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have : Fact (1 < n) := ⟨h⟩
    simp [ZMod.val_one]
  · have : n = 1 := by omega
    subst this
    have : p = 1 := Nat.dvd_one.mp hp
    subst this
    exact jacobiSym.one_right _

/-- prime power case -/
private lemma prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hodd : Odd (p ^ k)) (χ : (ZMod (p ^ k))ˣ →* ℤˣ) :
    ∃ q : ℕ, q ∣ p ^ k ∧ Squarefree q ∧ ∀ u : (ZMod (p ^ k))ˣ,
      (χ u : ℤ) = jacobiSym ((u : ZMod (p ^ k)).val : ℤ) q := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : Even (2 ^ k) := (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩)
    exact (Nat.not_even_iff_odd.mpr hodd) this
  have hn : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : NeZero (p ^ k) := ⟨hn⟩
  have hcyc : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hpow : ∀ u : (ZMod (p ^ k))ˣ, ∃ n : ℕ, g ^ n = u := by
    intro u
    have := hg u
    rw [← mem_powers_iff_mem_zpowers] at this
    exact this
  rcases Int.units_eq_one_or (χ g) with h1 | h1
  · refine ⟨1, one_dvd _, squarefree_one, fun u => ?_⟩
    obtain ⟨n, rfl⟩ := hpow u
    rw [map_pow, h1, one_pow, jacobiSym.one_right]; rfl
  · -- χ g = -1
    refine ⟨p, dvd_pow_self p hk.ne', hp.squarefree, fun u => ?_⟩
    -- j g = -1
    have hj : ∀ n : ℕ, jacobiSym (((g ^ n : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) p =
        (jacobiSym ((g : ZMod (p ^ k)).val : ℤ) p) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero]; exact jac_one (p ^ k) p hn (dvd_pow_self p hk.ne')
      | succ n ih => rw [pow_succ, jac_mul (p ^ k) p (dvd_pow_self p hk.ne') hn, ih, pow_succ]
    have hjg : jacobiSym ((g : ZMod (p ^ k)).val : ℤ) p = -1 := by
      -- a non-residue gives a unit with symbol -1
      obtain ⟨c', hc'⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
      have hc0 : c' ≠ 0 := by rintro rfl; exact hc' ⟨0, by simp⟩
      set c := c'.val with hc
      have hcp : c < p := ZMod.val_lt c'
      have hc_pos : c ≠ 0 := by
        intro h; apply hc0; rwa [hc, ZMod.val_eq_zero] at h
      have hcop : Nat.Coprime c p := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hc_pos) hd) (by omega))
      have hcop' : Nat.Coprime c (p ^ k) := Nat.Coprime.pow_right k hcop
      set u₀ := ZMod.unitOfCoprime c hcop' with hu₀
      have hu₀val : (u₀ : ZMod (p ^ k)).val = c := by
        rw [hu₀, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        apply Nat.mod_eq_of_lt
        exact lt_of_lt_of_le hcp (Nat.le_self_pow hk.ne' p)
      have hnr : jacobiSym (c : ℤ) p = -1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff' p]
        rw [hc, ZMod.natCast_zmod_val]
        exact hc'
      obtain ⟨n, hn'⟩ := hpow u₀
      have := hj n
      rw [hn', hu₀val, hnr] at this
      rcases jacobiSym.trichotomy ((g : ZMod (p ^ k)).val : ℤ) p with h0 | h1' | hm
      · rw [h0] at this
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at this
        · rw [zero_pow hpos.ne'] at this; norm_num at this
      · rw [h1', one_pow] at this; norm_num at this
      · exact hm
    obtain ⟨n, rfl⟩ := hpow u
    rw [map_pow, h1, hj n, hjg]
    simp
    
/-- the Chinese remainder isomorphism on unit groups -/
private noncomputable def E {a b : ℕ} (hab : Nat.Coprime a b) : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits

private lemma E_fst {a b : ℕ} [NeZero (a * b)] (hab : Nat.Coprime a b) (u : (ZMod (a * b))ˣ) :
    (((E hab u).1 : ZMod a)) = (((u : ZMod (a * b)).val : ℕ) : ZMod a) := by
  have h : (u : ZMod (a * b)) = (((u : ZMod (a * b)).val : ℕ) : ZMod (a * b)) := (ZMod.natCast_zmod_val _).symm
  have h2 : ((E hab u).1 : ZMod a) = ((ZMod.chineseRemainder hab) (u : ZMod (a * b))).1 := by
    simp [E, MulEquiv.prodUnits, Units.mapEquiv]
  rw [h2]
  conv_lhs => rw [h]
  rw [map_natCast]
  simp

private lemma E_snd {a b : ℕ} [NeZero (a * b)] (hab : Nat.Coprime a b) (u : (ZMod (a * b))ˣ) :
    (((E hab u).2 : ZMod b)) = (((u : ZMod (a * b)).val : ℕ) : ZMod b) := by
  have h : (u : ZMod (a * b)) = (((u : ZMod (a * b)).val : ℕ) : ZMod (a * b)) := (ZMod.natCast_zmod_val _).symm
  have h2 : ((E hab u).2 : ZMod b) = ((ZMod.chineseRemainder hab) (u : ZMod (a * b))).2 := by
    simp [E, MulEquiv.prodUnits, Units.mapEquiv]
  rw [h2]
  conv_lhs => rw [h]
  rw [map_natCast]
  simp

private lemma jac_val {n q : ℕ} (hq : q ∣ n) (hn : n ≠ 0) (x : ℕ) (u : (ZMod n)ˣ) (hu : ((u : ZMod n)) = (x : ZMod n)) :
    jacobiSym ((u : ZMod n).val : ℤ) q = jacobiSym (x : ℤ) q := by
  have : NeZero n := ⟨hn⟩
  apply jacobiSym.mod_left'
  rw [hu, ZMod.val_natCast]
  have : (x % n : ℕ) % q = x % q := Nat.mod_mod_of_dvd _ hq
  exact_mod_cast this

private lemma main_ind : ∀ m : ℕ, Odd m → ∀ χ : (ZMod m)ˣ →* ℤˣ,
    ∃ q : ℕ, q ∣ m ∧ Squarefree q ∧ ∀ u : (ZMod m)ˣ, (χ u : ℤ) = jacobiSym ((u : ZMod m).val : ℤ) q := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact fun hodd χ => prime_power p k hp hk hodd χ
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _ χ
    refine ⟨1, dvd_rfl, squarefree_one, fun u => ?_⟩
    have hu : u = 1 := Units.ext (Subsingleton.elim _ _)
    subst hu
    rw [map_one, jacobiSym.one_right]; rfl
  | coprime a b ha hb hab iha ihb =>
    intro hodd χ
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    set χ' : (ZMod a)ˣ × (ZMod b)ˣ →* ℤˣ := χ.comp (E hab).symm.toMonoidHom with hχ'
    obtain ⟨q₁, hq₁, hs₁, h₁⟩ := iha hoa (χ'.comp (MonoidHom.inl _ _))
    obtain ⟨q₂, hq₂, hs₂, h₂⟩ := ihb hob (χ'.comp (MonoidHom.inr _ _))
    have hcop : Nat.Coprime q₁ q₂ := Nat.Coprime.of_dvd hq₁ hq₂ hab
    have hna : a ≠ 0 := by omega
    have hnb : b ≠ 0 := by omega
    refine ⟨q₁ * q₂, mul_dvd_mul hq₁ hq₂, Nat.squarefree_mul_iff.mpr ⟨hcop, hs₁, hs₂⟩, fun u => ?_⟩
    have : NeZero (a * b) := ⟨mul_ne_zero hna hnb⟩
    have hq1ne : q₁ ≠ 0 := hs₁.ne_zero
    have hq2ne : q₂ ≠ 0 := hs₂.ne_zero
    have : NeZero q₁ := ⟨hq1ne⟩
    have : NeZero q₂ := ⟨hq2ne⟩
    have hsplit : χ u = χ' (E hab u) := by
      rw [hχ']; simp
    have hprod : χ' (E hab u) = χ' ((E hab u).1, 1) * χ' (1, (E hab u).2) := by
      rw [← map_mul]; simp
    rw [hsplit, hprod]
    have e1 := h₁ (E hab u).1
    have e2 := h₂ (E hab u).2
    simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at e1 e2
    rw [Units.val_mul, e1, e2, jacobiSym.mul_right]
    congr 1
    · exact jac_val hq₁ hna _ _ (E_fst hab u)
    · exact jac_val hq₂ hnb _ _ (E_snd hab u)

end P246zQC

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_char (m : ℕ) (hm : Odd m) (χ : (ZMod m)ˣ →* ℤˣ) :
    ∃ q : ℕ, q ∣ m ∧ Squarefree q ∧ (χ ≠ 1 → 1 < q) ∧
      ∀ u : (ZMod m)ˣ, (χ u : ℤ) = jacobiSym ((u : ZMod m).val : ℤ) q := by
  obtain ⟨q, hq, hs, h⟩ := P246zQC.main_ind m hm χ
  refine ⟨q, hq, hs, fun hne => ?_, h⟩
  by_contra hle
  have hq1 : q = 1 := by
    have := hs.ne_zero
    omega
  apply hne
  ext u
  rw [h u, hq1, jacobiSym.one_right]
  rfl
