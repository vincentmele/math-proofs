/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_poolcount`, Prove2Me theorem 11412847-9419-5c9c-8df5-cddc4429b561
  https://prove2.me/theorems/11412847-9419-5c9c-8df5-cddc4429b561
Submission fbc3c4a2-70de-4fc5-b479-d3e732e63372 by vincentmele,
  submitted 2026-12-30 04:56 UTC, accepted 2026-12-30 05:00 UTC.
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolcount`;
  23 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_abscount
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_8_davenport
import Theorems.Thm_LarsenShiftedCarmichael_p246x_cover_units

/-! Proof of `p246f_poolcount` from its abstract form `p246f_abscount`.

The group is `Γ = (ZMod L)ˣ × (ZMod k)ˣ × Multiplicative (ZMod ℓ₀)` and `a p = (p mod L, p mod k, 1)`.
With `n₁` the odd part of `φ(L)`, `n₂` the odd part of `φ(k) ℓ₀` and `n₄` the 2-part of `φ(L) φ(k) ℓ₀`,
the target `g = (1, τ (∏ A)⁻¹, 1)` has `g ^ n₂ = 1`. The kernel `K` of `x ↦ x ^ (n₁ n₄)` has exponent
`m₁ ∣ n₁ n₄` (so `m₁` is coprime to `n₂`) and `m₁ ∣ λ(L) 2^{v₂ φ(k)} ℓ₀`; Davenport's lemma 4.8 is
applied to `K`. A character of `Γ` trivial on `K` and of prime order `s` has `s ≠ 2`, and factors as
`ψ(p mod k) · c`; if `ψ = 1` then `c ≠ 1` and every prime counts, otherwise `ψ` is a Dirichlet character
and the concrete non-concentration bound applies with `z = c⁻¹`. The covering bound is transferred to
the units mod `k` through the set `U = {s.2.1 · v : s ∈ S, v ^ (n₁ n₄) = 1}`, whose size is at most
`φ(k) / (R' ℓ₀)` by two injectivity counts. Finally `∏_T a p = g` gives the three congruences. -/

namespace P246fPool

open LarsenShiftedCarmichael

/-! ### Number theory: the odd part and the three exponents -/

/-- The odd part of `n`. -/
private def oddp (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

private lemma two_pow_mul_oddp (n : ℕ) : 2 ^ n.factorization 2 * oddp n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

private lemma oddp_dvd (n : ℕ) : oddp n ∣ n := Nat.ordCompl_dvd n 2

private lemma oddp_mul (a b : ℕ) : oddp (a * b) = oddp a * oddp b := Nat.ordCompl_mul a b 2

private lemma coprime_two_oddp {n : ℕ} (hn : n ≠ 0) : Nat.Coprime 2 (oddp n) :=
  Nat.coprime_ordCompl Nat.prime_two hn

private lemma nt_exists (a c ℓ : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hℓ : ℓ ≠ 0)
    (h : ∀ r ∈ a.primeFactors, r ≠ 2 → ¬ r ∣ c * ℓ) :
    ∃ n₁ n₂ n₄ : ℕ, Nat.Coprime n₁ n₂ ∧ Nat.Coprime n₁ n₄ ∧ Nat.Coprime n₂ n₄ ∧
      n₁ * n₂ * n₄ = a * (c * ℓ) ∧ a ∣ n₁ * n₄ ∧ Nat.Coprime 2 n₂ ∧
      (∀ d, d ∣ n₁ * n₄ → d ∣ c → d ∣ 2 ^ padicValNat 2 c) ∧
      (∀ d, Nat.Coprime 2 d → d ∣ c → d ∣ n₂) := by
  have hcl : c * ℓ ≠ 0 := mul_ne_zero hc hℓ
  have ho1 := coprime_two_oddp ha
  have ho2 := coprime_two_oddp hcl
  have h12 : Nat.Coprime (oddp a) (oddp (c * ℓ)) := by
    apply Nat.coprime_of_dvd
    intro r hr hra hrb
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp ho1 hra
    exact h r (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hra (oddp_dvd a), ha⟩) hr2
      (dvd_trans hrb (oddp_dvd _))
  have h14 : Nat.Coprime (oddp a) (2 ^ a.factorization 2 * 2 ^ (c * ℓ).factorization 2) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ho1.symm) (Nat.Coprime.pow_right _ ho1.symm)
  have h24 : Nat.Coprime (oddp (c * ℓ)) (2 ^ a.factorization 2 * 2 ^ (c * ℓ).factorization 2) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ho2.symm) (Nat.Coprime.pow_right _ ho2.symm)
  have hA := two_pow_mul_oddp a
  have hB := two_pow_mul_oddp (c * ℓ)
  have hC := two_pow_mul_oddp c
  have hcd : oddp c ∣ oddp (c * ℓ) := by rw [oddp_mul]; exact dvd_mul_right _ _
  refine ⟨oddp a, oddp (c * ℓ), 2 ^ a.factorization 2 * 2 ^ (c * ℓ).factorization 2,
    h12, h14, h24, ?_, ?_, ho2, ?_, ?_⟩
  · calc oddp a * oddp (c * ℓ) * (2 ^ a.factorization 2 * 2 ^ (c * ℓ).factorization 2)
        = (2 ^ a.factorization 2 * oddp a) * (2 ^ (c * ℓ).factorization 2 * oddp (c * ℓ)) := by ring
      _ = a * (c * ℓ) := by rw [hA, hB]
  · refine ⟨2 ^ (c * ℓ).factorization 2, ?_⟩
    calc oddp a * (2 ^ a.factorization 2 * 2 ^ (c * ℓ).factorization 2)
        = (2 ^ a.factorization 2 * oddp a) * 2 ^ (c * ℓ).factorization 2 := by ring
      _ = a * 2 ^ (c * ℓ).factorization 2 := by rw [hA]
  · intro d hd hdc
    have hcop : Nat.Coprime d (oddp c) := by
      have h1 : Nat.Coprime (oddp a * (2 ^ a.factorization 2 * 2 ^ (c * ℓ).factorization 2))
          (oddp (c * ℓ)) := Nat.Coprime.mul_left h12 h24.symm
      exact (h1.coprime_dvd_left hd).coprime_dvd_right hcd
    rw [← Nat.factorization_def c Nat.prime_two]
    rw [← hC] at hdc
    exact hcop.dvd_of_dvd_mul_right hdc
  · intro d hd2 hdc
    refine dvd_trans ?_ hcd
    rw [← hC] at hdc
    exact (Nat.Coprime.pow_right _ hd2.symm).dvd_of_dvd_mul_left hdc

/-! ### Group-theoretic helpers -/

private lemma eq_one_of_cop {M : Type*} [Monoid M] {x : M} {a b : ℕ} (h : Nat.Coprime a b)
    (ha : x ^ a = 1) (hb : x ^ b = 1) : x = 1 :=
  (pow_eq_one_iff_of_coprime h).mp ⟨ha, hb⟩

private lemma pow_one_of_dvd {M : Type*} [Monoid M] {x : M} {d n : ℕ} (hx : x ^ d = 1) (h : d ∣ n) :
    x ^ n = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [pow_mul, hx, one_pow]

private lemma mult_pow_card {ℓ : ℕ} [NeZero ℓ] (w : Multiplicative (ZMod ℓ)) : w ^ ℓ = 1 := by
  have h := pow_card_eq_one (G := Multiplicative (ZMod ℓ)) (x := w)
  rwa [Fintype.card_multiplicative, ZMod.card] at h

/-- The group. -/
private abbrev Gm (L k ℓ₀ : ℕ) : Type := (ZMod L)ˣ × (ZMod k)ˣ × Multiplicative (ZMod ℓ₀)

/-- The unit `p mod m` (or `1` if `p` is not coprime to `m`). -/
private noncomputable def uu (m p : ℕ) : (ZMod m)ˣ :=
  if h : Nat.Coprime p m then ZMod.unitOfCoprime p h else 1

private lemma coe_uu {m p : ℕ} (h : Nat.Coprime p m) : ((uu m p : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := by
  rw [uu, dif_pos h, ZMod.coe_unitOfCoprime]

/-- The map `a`. -/
private noncomputable def aa (L k ℓ₀ p : ℕ) : Gm L k ℓ₀ :=
  (uu L p, uu k p, Multiplicative.ofAdd (1 : ZMod ℓ₀))

/-- `Finset.mem_filter` for any decidability instance (found by unification). -/
private theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := Finset.mem_filter

private lemma final_cmp (P Q B₁ B₂ Y : ℝ) (hQ : 0 ≤ Q) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hY : 0 ≤ Y)
    (h : P * Q * B₂ ≤ Y) : P * Q * B₁ ≤ Y := by
  rcases le_or_gt 0 P with hP | hP
  · exact le_trans (mul_le_mul_of_nonneg_left hB (mul_nonneg hP hQ)) h
  · nlinarith [mul_nonneg hQ hB₁]

variable {L k ℓ₀ : ℕ}

private lemma gm_pow_eq_one (x : Gm L k ℓ₀) (N : ℕ) :
    x ^ N = 1 ↔ x.1 ^ N = 1 ∧ x.2.1 ^ N = 1 ∧ x.2.2 ^ N = 1 := by
  simp only [Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_one, Prod.snd_one]

private lemma card_Gm [NeZero L] [NeZero k] [NeZero ℓ₀] :
    Fintype.card (Gm L k ℓ₀) = Nat.totient L * (Nat.totient k * ℓ₀) := by
  simp only [Gm, Fintype.card_prod, ZMod.card_units_eq_totient, Fintype.card_multiplicative,
    ZMod.card]

private lemma ker_pow_bound [NeZero ℓ₀] (n₁₄ e : ℕ) (hv : ∀ d, d ∣ n₁₄ → d ∣ Nat.totient k → d ∣ 2 ^ e)
    (x : Gm L k ℓ₀) (hx : x ^ n₁₄ = 1) : x ^ (carLam L * 2 ^ e * ℓ₀) = 1 := by
  rw [gm_pow_eq_one] at hx ⊢
  obtain ⟨-, h2, -⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · exact pow_one_of_dvd (Monoid.pow_exponent_eq_one x.1)
      (dvd_mul_of_dvd_left (dvd_mul_right (carLam L) _) _)
  · have hd : orderOf x.2.1 ∣ 2 ^ e :=
      hv _ (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient _))
    exact pow_one_of_dvd (orderOf_dvd_iff_pow_eq_one.mp hd)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · exact pow_one_of_dvd (mult_pow_card x.2.2) (dvd_mul_left _ _)

private lemma prod_eq_g (T A : Finset ℕ) (τ : ℕ) (hT : ∀ p ∈ T, Nat.Coprime p L ∧ Nat.Coprime p k)
    (uA uτ : (ZMod k)ˣ) (huA : (uA : ZMod k) = ((∏ p ∈ A, p : ℕ) : ZMod k))
    (huτ : (uτ : ZMod k) = (τ : ZMod k))
    (h : ∏ p ∈ T, aa L k ℓ₀ p = ((1 : (ZMod L)ˣ), uτ * uA⁻¹, (1 : Multiplicative (ZMod ℓ₀)))) :
    (∏ p ∈ T, p) ≡ 1 [MOD L] ∧ (∏ p ∈ A, p) * (∏ p ∈ T, p) ≡ τ [MOD k] ∧
      T.card ≡ 0 [MOD ℓ₀] := by
  have h1 : ∏ p ∈ T, uu L p = 1 := by
    have := congrArg Prod.fst h
    rw [Prod.fst_prod] at this
    exact this
  have h2 : ∏ p ∈ T, uu k p = uτ * uA⁻¹ := by
    have := congrArg (fun x => x.2.1) h
    simp only [Prod.snd_prod, Prod.fst_prod] at this
    exact this
  have h3 : ∏ _p ∈ T, (Multiplicative.ofAdd (1 : ZMod ℓ₀)) = 1 := by
    have := congrArg (fun x => x.2.2) h
    simp only [Prod.snd_prod] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have e : ((∏ p ∈ T, uu L p : (ZMod L)ˣ) : ZMod L) = ((∏ p ∈ T, p : ℕ) : ZMod L) := by
      rw [Units.coe_prod, Nat.cast_prod]
      exact Finset.prod_congr rfl (fun p hp => coe_uu (hT p hp).1)
    rw [h1, Units.val_one] at e
    rw [← ZMod.natCast_eq_natCast_iff, ← e, Nat.cast_one]
  · have e : ((uA * ∏ p ∈ T, uu k p : (ZMod k)ˣ) : ZMod k) =
        (((∏ p ∈ A, p) * ∏ p ∈ T, p : ℕ) : ZMod k) := by
      rw [Units.val_mul, Units.coe_prod, huA, Nat.cast_mul, Nat.cast_prod (s := T)]
      congr 1
      exact Finset.prod_congr rfl (fun p hp => coe_uu (hT p hp).2)
    have h2' : uA * ∏ p ∈ T, uu k p = uτ := by
      rw [h2, mul_comm uτ, mul_inv_cancel_left]
    rw [h2', huτ] at e
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp e.symm
  · have e := congrArg Multiplicative.toAdd h3
    rw [Finset.prod_const, toAdd_pow, toAdd_ofAdd, toAdd_one, Nat.smul_one_eq_cast] at e
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero]
    exact e

/-! ### The covering count -/

/-- The set of units `s.2.1 * v` with `s ∈ S` and `v ^ N = 1`. -/
private noncomputable def Uset [NeZero k] (S : Finset (Gm L k ℓ₀)) (N : ℕ) : Finset (ZMod k)ˣ :=
  (S ×ˢ (Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1)).image fun x => x.1.2.1 * x.2

private lemma mem_Uset [NeZero k] (S : Finset (Gm L k ℓ₀)) (N : ℕ) (s : Gm L k ℓ₀) (hs : s ∈ S)
    (v : (ZMod k)ˣ) (hv : v ^ N = 1) : s.2.1 * v ∈ Uset S N :=
  Finset.mem_image.2 ⟨(s, v), Finset.mem_product.2 ⟨hs, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩,
    rfl⟩

private lemma card_Uset [NeZero L] [NeZero k] [NeZero ℓ₀] (n₂ N : ℕ) (hcop : Nat.Coprime n₂ N)
    (hcL : Nat.Coprime n₂ (Nat.totient L))
    (R R' : ℝ) (hR' : R' * ℓ₀ ≤ R) (S S₂ : Finset (Gm L k ℓ₀)) (hS₂ : ∀ x ∈ S₂, x ^ n₂ = 1)
    (hSR : R * S.card ≤ S₂.card) : R' * ((Uset S N).card : ℝ) ≤ k := by
  -- `|S₂| ≤ |W| ℓ₀`
  have h1 : S₂.card ≤ (Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card * ℓ₀ := by
    have : S₂.card ≤ ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1) ×ˢ
        (Finset.univ : Finset (Multiplicative (ZMod ℓ₀)))).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x.2.1, x.2.2)) ?_ ?_
      · intro x hx
        have := (gm_pow_eq_one x n₂).1 (hS₂ x (Finset.mem_coe.1 hx))
        exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, this.2.1⟩, Finset.mem_univ _⟩)
      · intro x hx y hy hxy
        have hx1 : x.1 = 1 := eq_one_of_cop hcL
          ((gm_pow_eq_one x n₂).1 (hS₂ x (Finset.mem_coe.1 hx))).1 (ZMod.pow_totient _)
        have hy1 : y.1 = 1 := eq_one_of_cop hcL
          ((gm_pow_eq_one y n₂).1 (hS₂ y (Finset.mem_coe.1 hy))).1 (ZMod.pow_totient _)
        simp only [Prod.mk.injEq] at hxy
        exact Prod.ext (hx1.trans hy1.symm) (Prod.ext hxy.1 hxy.2)
    rwa [Finset.card_product, Finset.card_univ, Fintype.card_multiplicative, ZMod.card] at this
  -- `|W| |V| ≤ φ(k)`
  have h2 : (Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card *
      (Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card ≤ Nat.totient k := by
    rw [← Finset.card_product, ← ZMod.card_units_eq_totient, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun x => x.1 * x.2)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hxy hxy'
    dsimp only at he
    have e1 : (x'⁻¹ * x) ^ n₂ = 1 := by rw [mul_pow, inv_pow, hxy.1, hxy'.1, inv_one, one_mul]
    have e2 : x'⁻¹ * x = y' * y⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
    have e3 : (x'⁻¹ * x) ^ N = 1 := by rw [e2, mul_pow, inv_pow, hxy.2, hxy'.2, inv_one, mul_one]
    have hz := eq_one_of_cop hcop e1 e3
    have hxx : x = x' := (inv_mul_eq_one.mp hz).symm
    subst hxx
    rw [Prod.mk.injEq]
    exact ⟨rfl, mul_left_cancel he⟩
  -- `|U| ≤ |S| |V|`
  have h3 : (Uset S N).card ≤ S.card * (Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card := by
    unfold Uset
    rw [← Finset.card_product]
    exact Finset.card_image_le
  have hℓpos : (0 : ℝ) < ℓ₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ₀))
  have h1' : (S₂.card : ℝ) ≤
      ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card : ℝ) * ℓ₀ := by exact_mod_cast h1
  have h2' : ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card : ℝ) *
      ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card : ℝ) ≤ k := by
    exact_mod_cast h2.trans (Nat.totient_le k)
  have h3' : ((Uset S N).card : ℝ) ≤
      (S.card : ℝ) * ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card : ℝ) := by
    exact_mod_cast h3
  rcases le_or_gt R' 0 with hR'0 | hR'0
  · nlinarith [Nat.cast_nonneg (α := ℝ) (Uset S N).card, Nat.cast_nonneg (α := ℝ) k]
  · have hS' : R' * S.card ≤ ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card : ℝ) := by
      have h4 := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg (α := ℝ) S.card)
      have h5 : R' * S.card * ℓ₀ ≤
          ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card : ℝ) * ℓ₀ := by linarith
      exact le_of_mul_le_mul_right h5 hℓpos
    calc R' * ((Uset S N).card : ℝ)
        ≤ R' * ((S.card : ℝ) * ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h3' hR'0.le
      _ = (R' * S.card) * ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card : ℝ) := by ring
      _ ≤ ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ n₂ = 1).card : ℝ) *
          ((Finset.univ.filter fun v : (ZMod k)ˣ => v ^ N = 1).card : ℝ) :=
          mul_le_mul_of_nonneg_right hS' (Nat.cast_nonneg _)
      _ ≤ k := h2'

/-! ### Non-concentration -/

open Classical in
private lemma ncLemma [NeZero ℓ₀] (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime ∧ Nat.Coprime p L ∧ Nat.Coprime p k)
    (n₁₄ n₂ : ℕ) (h2n₂ : Nat.Coprime 2 n₂) (hLd : Nat.totient L ∣ n₁₄)
    (hNΓ : ∀ x : Gm L k ℓ₀, (x ^ n₂) ^ n₁₄ = 1)
    (D R : ℝ) (hD : 1 ≤ D)
    (hNC : ∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < R → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ s = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ))
    (ξ : Gm L k ℓ₀ →* ℂ) (hξK : ∀ x : Gm L k ℓ₀, x ^ n₁₄ = 1 → ξ x = 1) (hξ1 : ξ ≠ 1)
    (s : ℕ) (hs : s.Prime) (hsR : (s : ℝ) < R) (hξs : ξ ^ s = 1)
    (t : Finset ℕ) (ht : ∀ p ∈ C, ξ (aa L k ℓ₀ p) ≠ 1 → p ∈ t) :
    (C.card : ℝ) ≤ D * t.card := by
  have hξs' : ∀ x, ξ x ^ s = 1 := fun x => by
    rw [← MonoidHom.pow_apply, hξs, MonoidHom.one_apply]
  have hs3 : 3 ≤ s := by
    by_contra hlt
    have hs2 : s = 2 := by have := hs.two_le; omega
    apply hξ1
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.one_apply]
    have h2 : ξ x ^ 2 = 1 := by rw [← hs2]; exact hξs' x
    refine eq_one_of_cop h2n₂ h2 ?_
    rw [← map_pow]
    exact hξK _ (hNΓ x)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ZMod k)ˣ →* ℂ, ∀ v, ψ v = ξ ((1 : (ZMod L)ˣ), v, (1 : Multiplicative (ZMod ℓ₀))) :=
    ⟨ξ.comp ((MonoidHom.inr (ZMod L)ˣ ((ZMod k)ˣ × Multiplicative (ZMod ℓ₀))).comp
      (MonoidHom.inl (ZMod k)ˣ (Multiplicative (ZMod ℓ₀)))), fun v => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ξ ((1 : (ZMod L)ˣ), (1 : (ZMod k)ˣ), Multiplicative.ofAdd (1 : ZMod ℓ₀)) :=
    ⟨_, rfl⟩
  have hξu : ∀ u : (ZMod L)ˣ, ξ (u, (1 : (ZMod k)ˣ), (1 : Multiplicative (ZMod ℓ₀))) = 1 := fun u =>
    hξK _ ((gm_pow_eq_one _ _).2 ⟨pow_one_of_dvd (ZMod.pow_totient u) hLd, one_pow _, one_pow _⟩)
  have hdec : ∀ (u : (ZMod L)ˣ) (v : (ZMod k)ˣ) (w : Multiplicative (ZMod ℓ₀)),
      ξ (u, v, w) = ψ v * ξ ((1 : (ZMod L)ˣ), (1 : (ZMod k)ˣ), w) := by
    intro u v w
    have : ((u, v, w) : Gm L k ℓ₀) = (u, (1 : (ZMod k)ˣ), (1 : Multiplicative (ZMod ℓ₀))) *
        (((1 : (ZMod L)ˣ), v, (1 : Multiplicative (ZMod ℓ₀))) * ((1 : (ZMod L)ˣ), (1 : (ZMod k)ˣ), w)) := by
      simp
    rw [this, map_mul, map_mul, hξu, one_mul, hψ]
  have hξa : ∀ p, ξ (aa L k ℓ₀ p) = ψ (uu k p) * c := fun p => by
    rw [hc]; exact hdec _ _ _
  by_cases hψ1 : ψ = 1
  · have hψv : ∀ v, ψ v = 1 := fun v => by rw [hψ1, MonoidHom.one_apply]
    have hc1 : c ≠ 1 := by
      intro hc1
      apply hξ1
      refine MonoidHom.ext fun x => ?_
      obtain ⟨u, v, w⟩ := x
      have hw : ((1 : (ZMod L)ˣ), (1 : (ZMod k)ˣ), w) =
          ((1 : (ZMod L)ˣ), (1 : (ZMod k)ˣ), Multiplicative.ofAdd (1 : ZMod ℓ₀)) ^
            (Multiplicative.toAdd w).val := by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        simp only [Prod.pow_snd]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
      rw [MonoidHom.one_apply, hdec, hψv, one_mul, hw, map_pow, ← hc, hc1, one_pow]
    have hsub : C ⊆ t := fun p hp => ht p hp (by rw [hξa, hψv, one_mul]; exact hc1)
    calc (C.card : ℝ) ≤ D * C.card := le_mul_of_one_le_left (Nat.cast_nonneg _) hD
      _ ≤ D * t.card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by linarith)
  · obtain ⟨χ, hχv⟩ : ∃ χ : DirichletCharacter ℂ k, ∀ v : (ZMod k)ˣ, χ v = ψ v :=
      ⟨MulChar.ofUnitHom ψ.toHomUnits, fun v => by
        rw [MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits]⟩
    have hχ1 : χ ≠ 1 := by
      intro h
      apply hψ1
      refine MonoidHom.ext fun v => ?_
      rw [← hχv, h, MulChar.one_apply_coe, MonoidHom.one_apply]
    have hχs : χ ^ s = 1 := by
      refine MulChar.ext fun v => ?_
      rw [MulChar.pow_apply_coe, hχv, MulChar.one_apply_coe, hψ]
      exact hξs' _
    have h := hNC s hs hs3 hsR χ hχ1 hχs c⁻¹
    refine le_trans h (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (by linarith))
    intro p hp
    rw [mem_filter'] at hp
    refine ht p hp.1 ?_
    rw [hξa]
    intro h1
    apply hp.2
    rw [← coe_uu (hC p hp.1).2.2, hχv]
    exact eq_inv_of_mul_eq_one_left h1

end P246fPool

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolcount (L k ℓ₀ : ℕ) (hL : 0 < L) (hk : 0 < k) (hℓ₀ : 0 < ℓ₀)
    (C A : Finset ℕ) (hAC : A ⊆ C) (hC : ∀ p ∈ C, p.Prime ∧ Nat.Coprime p L ∧ Nat.Coprime p k)
    (τ mo : ℕ) (hτ : Nat.Coprime τ k) (hmo : Odd mo) (hAτ : (∏ p ∈ A, p) ^ mo ≡ τ ^ mo [MOD k])
    (hL4 : ¬ 4 ∣ LarsenShiftedCarmichael.carLam L)
    (hLk : ∀ r ∈ (Nat.totient L).primeFactors, r ≠ 2 → ¬ r ∣ Nat.totient k * ℓ₀)
    (H : ℕ) (hk2 : 2 ^ padicValNat 2 (Nat.totient k) ≤ H)
    (D R : ℝ) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hNC : ∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < R → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ s = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ))
    (n : ℕ) (η R' : ℝ) (hn : 1 ≤ n) (hnC : n ≤ C.card) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hR' : R' * ℓ₀ ≤ R)
    (hcov : ∀ S ⊆ Finset.range k, R' * (S.card : ℝ) ≤ k →
      ((((C.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
        η * (((C.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ))
    (hlam : 2 ≤ LarsenShiftedCarmichael.carLam L)
    (hDavnum : ((LarsenShiftedCarmichael.carLam L * H * ℓ₀ : ℕ) : ℝ) *
      (2 + Real.log ((L * k * ℓ₀ : ℕ) : ℝ)) ≤ (LarsenShiftedCarmichael.carLam L : ℝ) ^ 2)
    (hlamR : 4 * (n : ℝ) * ((LarsenShiftedCarmichael.carLam L * H * ℓ₀ : ℕ) : ℝ) * R ≤
      (LarsenShiftedCarmichael.carLam L : ℝ) ^ 2)
    (m : ℕ) (hmJ : m ≤ LarsenShiftedCarmichael.carLam L ^ 10)
    (hcosm : Real.cos (1 / (2 * (LarsenShiftedCarmichael.carLam L : ℝ) ^ 2)) ^ m ≤
      Real.exp (-(LarsenShiftedCarmichael.carLam L : ℝ) ^ 5))
    (δ : ℝ) (hδ : ((L * k * ℓ₀ : ℕ) : ℝ) * ((LarsenShiftedCarmichael.carLam L ^ 10).choose m : ℝ) *
      (1 - 1 / D) ^ (LarsenShiftedCarmichael.carLam L ^ 10 - m) ≤ δ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1 / 4) (J' : ℕ) (hJJ' : LarsenShiftedCarmichael.carLam L ^ 10 ≤ J')
    (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ ((C \ A).card : ℝ) / 2)
    (hM : Real.exp (-(LarsenShiftedCarmichael.carLam L : ℝ) ^ 5) +
        Real.cos (1 / (2 * (LarsenShiftedCarmichael.carLam L : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * γ ^ 2 * J') ≤
          ((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (LarsenShiftedCarmichael.carLam L ^ 2 + 1)) :
    (1 - (δ + (A.card : ℝ) * ((LarsenShiftedCarmichael.carLam L ^ 10 : ℕ) : ℝ) / C.card)) *
        (((C \ A).card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) *
        (((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (LarsenShiftedCarmichael.carLam L ^ 2 + 1) -
          (Real.exp (-(LarsenShiftedCarmichael.carLam L : ℝ) ^ 5) +
            Real.cos (1 / (2 * (LarsenShiftedCarmichael.carLam L : ℝ) ^ 2)) ^ J' +
            2 * Real.exp (-2 * γ ^ 2 * J'))) ≤
      ((((C \ A).powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ (∏ p ∈ T, p) ≡ 1 [MOD L] ∧
          (∏ p ∈ A, p) * (∏ p ∈ T, p) ≡ τ [MOD k] ∧ T.card ≡ 0 [MOD ℓ₀]).card : ℕ) : ℝ) := by
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero ℓ₀ := ⟨hℓ₀.ne'⟩
  have hφL : Nat.totient L ≠ 0 := (Nat.totient_pos.mpr hL).ne'
  have hφk : Nat.totient k ≠ 0 := (Nat.totient_pos.mpr hk).ne'
  obtain ⟨n₁, n₂, n₄, h12, h14, h24, hN, hLd, h2n₂, hvd, hgd⟩ :=
    P246fPool.nt_exists (Nat.totient L) (Nat.totient k) ℓ₀ hφL hφk hℓ₀.ne' hLk
  have h2414 : Nat.Coprime n₂ (n₁ * n₄) := Nat.Coprime.mul_right h12.symm h24
  have hn2L : Nat.Coprime n₂ (Nat.totient L) := h2414.coprime_dvd_right hLd
  -- the size of the group
  have hcardle : Fintype.card (P246fPool.Gm L k ℓ₀) ≤ L * k * ℓ₀ := by
    rw [P246fPool.card_Gm]
    calc Nat.totient L * (Nat.totient k * ℓ₀) ≤ L * (k * ℓ₀) :=
          Nat.mul_le_mul (Nat.totient_le L) (Nat.mul_le_mul (Nat.totient_le k) le_rfl)
      _ = L * k * ℓ₀ := by ring
  have hcardpos : 0 < Fintype.card (P246fPool.Gm L k ℓ₀) := Fintype.card_pos
  have hNΓ : ∀ x : P246fPool.Gm L k ℓ₀, x ^ (n₁ * n₂ * n₄) = 1 := fun x => by
    rw [hN, ← P246fPool.card_Gm (L := L) (k := k) (ℓ₀ := ℓ₀)]
    exact pow_card_eq_one
  have hcardR : (Fintype.card (P246fPool.Gm L k ℓ₀) : ℝ) ≤ ((L * k * ℓ₀ : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcardle
  have hinv : ((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ ≤ (Fintype.card (P246fPool.Gm L k ℓ₀) : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr hcardpos) hcardR
  -- the target `g`
  have hAk : Nat.Coprime (∏ p ∈ A, p) k :=
    Nat.Coprime.prod_left (fun p hp => (hC p (hAC hp)).2.2)
  obtain ⟨uA, huA⟩ : ∃ u : (ZMod k)ˣ, (u : ZMod k) = ((∏ p ∈ A, p : ℕ) : ZMod k) :=
    ⟨ZMod.unitOfCoprime _ hAk, ZMod.coe_unitOfCoprime _ _⟩
  obtain ⟨uτ, huτ⟩ : ∃ u : (ZMod k)ˣ, (u : ZMod k) = (τ : ZMod k) :=
    ⟨ZMod.unitOfCoprime _ hτ, ZMod.coe_unitOfCoprime _ _⟩
  have hg : ((1 : (ZMod L)ˣ), uτ * uA⁻¹, (1 : Multiplicative (ZMod ℓ₀))) ^ n₂ = 1 := by
    rw [P246fPool.gm_pow_eq_one]
    refine ⟨one_pow _, ?_, one_pow _⟩
    have hmo1 : (uτ * uA⁻¹) ^ mo = 1 := by
      have : uτ ^ mo = uA ^ mo := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, huA, huτ]
        exact_mod_cast ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hAτ).symm)
      rw [mul_pow, inv_pow, this, mul_inv_cancel]
    have hd : orderOf (uτ * uA⁻¹) ∣ n₂ := hgd _
      (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hmo1) (Nat.coprime_two_left.mpr hmo))
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient _))
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  -- the kernel `K` and its exponent `m₁`
  obtain ⟨K, hmemK⟩ : ∃ K : Subgroup (P246fPool.Gm L k ℓ₀), ∀ x, x ∈ K ↔ x ^ (n₁ * n₄) = 1 :=
    ⟨(powMonoidHom (n₁ * n₄)).ker, fun x => by rw [MonoidHom.mem_ker, powMonoidHom_apply]⟩
  have hm₁ : ∀ x : P246fPool.Gm L k ℓ₀, x ^ (n₁ * n₄) = 1 → x ^ Monoid.exponent K = 1 := by
    intro x hx
    have := Monoid.pow_exponent_eq_one (⟨x, (hmemK x).2 hx⟩ : K)
    simpa using congrArg Subtype.val this
  have hexp_dvd : Monoid.exponent K ∣ n₁ * n₄ :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => Subtype.ext (by simpa using (hmemK x).1 x.2))
  have hcop : Nat.Coprime n₂ (Monoid.exponent K) := h2414.coprime_dvd_right hexp_dvd
  have hexp_le : Monoid.exponent K ≤ LarsenShiftedCarmichael.carLam L * H * ℓ₀ := by
    have hd : Monoid.exponent K ∣
        LarsenShiftedCarmichael.carLam L * 2 ^ padicValNat 2 (Nat.totient k) * ℓ₀ :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => Subtype.ext (by
        simpa using P246fPool.ker_pow_bound (n₁ * n₄) _ hvd x.1 ((hmemK x).1 x.2)))
    have hpos : 0 < LarsenShiftedCarmichael.carLam L * 2 ^ padicValNat 2 (Nat.totient k) * ℓ₀ :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) hℓ₀
    calc Monoid.exponent K ≤ _ := Nat.le_of_dvd hpos hd
      _ ≤ LarsenShiftedCarmichael.carLam L * H * ℓ₀ :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hk2) le_rfl
  -- apply the abstract count
  refine P246fPool.final_cmp _ _ _ _ _ (Nat.cast_nonneg _) (sub_nonneg.mpr hM) ?hBB (Nat.cast_nonneg _)
    (le_trans (LarsenShiftedCarmichael.p246f_abscount (Γ := P246fPool.Gm L k ℓ₀) n₁ n₂ n₄ h12 h14 h24
      hNΓ (P246fPool.aa L k ℓ₀) C A hAC _ hg (LarsenShiftedCarmichael.carLam L) (Monoid.exponent K)
      hlam hm₁ hcop ?hDav n D R η hn hnC hD hR hnDη ?hlamR ?hNC ?hCov m hmJ hcosm δ ?hδ γ hγ hγ' J'
      hJJ' hJ'U ?hM) (Nat.cast_le.mpr (Finset.card_le_card ?hsub)))
  case hBB =>
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hinv
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)) _
  case hDav =>
    intro m b hb hm
    have hcardK : Fintype.card K ≤ Fintype.card (P246fPool.Gm L k ℓ₀) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hKpos : 0 < Fintype.card K := Fintype.card_pos
    have hA : (Monoid.exponent K : ℝ) * (2 + Real.log (Fintype.card K)) ≤
        (LarsenShiftedCarmichael.carLam L : ℝ) ^ 2 := by
      refine le_trans ?_ hDavnum
      have hlog : Real.log (Fintype.card K) ≤ Real.log ((L * k * ℓ₀ : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hKpos) (Nat.cast_le.mpr (hcardK.trans hcardle))
      have hlog0 : 0 ≤ Real.log (Fintype.card K) := Real.log_nonneg (Nat.one_le_cast.mpr hKpos)
      exact mul_le_mul (Nat.cast_le.mpr hexp_le) (by linarith) (by linarith) (Nat.cast_nonneg _)
    have hD2 := (LarsenShiftedCarmichael.lemma_4_8_davenport (A := K)
      (LarsenShiftedCarmichael.carLam L) hlam hA).2 m hm (fun i => ⟨b i, (hmemK _).2 (hb i)⟩)
    refine le_trans hD2 (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro I hI
    rw [P246fPool.mem_filter'] at hI ⊢
    refine ⟨hI.1, ?_⟩
    have := congrArg Subtype.val hI.2
    rw [Subgroup.val_finsetProd] at this
    exact this
  case hlamR =>
    have h1 : ((Monoid.exponent K : ℕ) : ℝ) ≤
        ((LarsenShiftedCarmichael.carLam L * H * ℓ₀ : ℕ) : ℝ) := Nat.cast_le.mpr hexp_le
    have h2 : (0 : ℝ) ≤ 4 * n := by positivity
    calc 4 * (n : ℝ) * (Monoid.exponent K : ℝ) * R
        ≤ 4 * (n : ℝ) * ((LarsenShiftedCarmichael.carLam L * H * ℓ₀ : ℕ) : ℝ) * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (by linarith)
      _ ≤ _ := hlamR
  case hNC =>
    intro ξ hξK hξ1 s hs hsR hξs
    exact P246fPool.ncLemma C hC (n₁ * n₄) n₂ h2n₂ hLd
      (fun x => by
        rw [← pow_mul, show n₂ * (n₁ * n₄) = n₁ * n₂ * n₄ by ring]
        exact hNΓ x)
      D R hD hNC ξ hξK hξ1 s hs hsR hξs _ (fun p hp h => P246fPool.mem_filter'.2 ⟨hp, h⟩)
  case hCov =>
    intro S _ hSR
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (LarsenShiftedCarmichael.p246x_cover_units C (fun p hp => (hC p hp).1) k n hk (P246fPool.uu k)
        (fun p hp => P246fPool.coe_uu (hC p hp).2.2) R' η hcov (P246fPool.Uset S (n₁ * n₄))
        (P246fPool.card_Uset n₂ (n₁ * n₄) h2414 hn2L R R' hR' S _
          (fun x hx => (P246fPool.mem_filter'.1 hx).2) hSR))
    intro T hT
    rw [P246fPool.mem_filter'] at hT ⊢
    obtain ⟨hT1, s, hs, h, hh, hprod⟩ := hT
    refine ⟨hT1, ?_⟩
    have e : ∏ p ∈ T, P246fPool.uu k p = s.2.1 * h.2.1 := by
      have := congrArg (fun x => x.2.1) hprod
      simp only [Prod.snd_prod, Prod.fst_prod, Prod.snd_mul, Prod.fst_mul] at this
      exact this
    rw [e]
    exact P246fPool.mem_Uset S (n₁ * n₄) s hs h.2.1 ((P246fPool.gm_pow_eq_one h _).1 hh).2.1
  case hδ =>
    refine le_trans ?_ hδ
    have h2 : (0 : ℝ) ≤ 1 - 1 / D := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hD
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg _))
      (pow_nonneg h2 _)
  case hM =>
    refine le_trans hM ?_
    exact mul_le_mul_of_nonneg_right hinv (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  case hsub =>
    intro T hT
    rw [P246fPool.mem_filter'] at hT ⊢
    obtain ⟨hTp, h1, h2, h3⟩ := hT
    refine ⟨hTp, h1, h2, ?_⟩
    have hTC : ∀ p ∈ T, Nat.Coprime p L ∧ Nat.Coprime p k := fun p hp => by
      have hpC := (Finset.mem_sdiff.1 ((Finset.mem_powerset.1 hTp) hp)).1
      exact ⟨(hC p hpC).2.1, (hC p hpC).2.2⟩
    exact P246fPool.prod_eq_g T A τ hTC uA uτ huA huτ h3
