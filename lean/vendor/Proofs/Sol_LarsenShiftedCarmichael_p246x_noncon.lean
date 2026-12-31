/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_noncon`, Prove2Me theorem e2230af4-e1bc-5d44-a8bf-b4507f8cf2f4
  https://prove2.me/theorems/e2230af4-e1bc-5d44-a8bf-b4507f8cf2f4
Submission 70c486c2-1ce9-4f25-8d42-0495b1e85930 by vincentmele,
  submitted 2026-12-30 00:38 UTC, accepted 2026-12-30 00:42 UTC.
Statement by vincentmele, published 2026-12-30 00:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_noncon`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246x_root
import Theorems.Thm_LarsenShiftedCarmichael_p246x_arc

/-!
Non-concentration of the pool for a character `χ` of `G = G₁ × G₂ × G₃ × H` that is non-trivial on `G₂`
(Larsen's argument in the proof of his Lemma 15).

Write `b_p` for the `G₂`-coordinate of `a p` and `ξ(x) = χ(1, x, 1, 1)`. Since `a p = rest_p · (1, b_p, 1, 1)` and
`rest_p ^ m₁ = 1`, `χ(a p) ^ m₁ = ξ''(b_p)` with `ξ'' = ξ ^ m₁`; `ξ'' ≠ 1` because `gcd(|G₂|, m₁) = 1`. Let `r` be the
number of values of `ξ''` (`p246x_arc`).
* `r < 4R`. For a prime `s ∣ r`, `ξ' = ξ''^{r/s}` is non-trivial of order `s`. If `s < R`, hypothesis (NC) gives at
  least `|P|/D` points with `ξ'(b_p) ≠ 1`; if `s ≥ R`, the kernel of `ξ'` has at most `|G₂|/R` elements and (Cov)
  gives the same (a set `A` of good points with `|P \ A| < |P|/D` has more than `(1 - n/D) C(|P|, n) ≥ η C(|P|, n)`
  `n`-subsets, all with product in the kernel). For those points `χ(a p) ≠ 1` and `χ(a p)^{m₁ r} = 1` with
  `m₁ r < 4 m₁ R ≤ λ²`, so `|1 + χ(a p)|/2 ≤ cos(π/(m₁ r)) ≤ cos(1/(2λ²))` (`p246x_root` (i)).
* `r ≥ 4R`. A point with `|1 + χ(a p)|/2 > cos(1/(2λ²))` has `χ(a p) = e^{iφ}`, `|φ| < 1/λ²` (`p246x_root` (ii)), so an
  `n`-subset of such points has `ξ''(∏ b_p) = e^{iψ}` with `|ψ| ≤ n m₁/λ²`; by `p246x_arc` (iv) these values come from
  at most `|G₂|/R` elements, and (Cov) gives the bound as before.
-/

open LarsenShiftedCarmichael Finset

namespace P246xNoncon

open Classical in
private lemma card_contain_le {ι : Type} (P : Finset ι) (n : ℕ) (p : ι) (hp : p ∈ P) :
    ((P.powersetCard n).filter fun T => p ∈ T).card ≤ (P.card - 1).choose (n - 1) := by
  have hmaps : ∀ T ∈ (P.powersetCard n).filter (fun T => p ∈ T), T.erase p ∈ (P.erase p).powersetCard (n - 1) := by
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    rw [mem_powersetCard]
    exact ⟨erase_subset_erase p hT.1.1, by rw [card_erase_of_mem hT.2, hT.1.2]⟩
  have hinj : Set.InjOn (fun T => T.erase p) ((P.powersetCard n).filter (fun T => p ∈ T) : Set (Finset ι)) := by
    intro T hT U hU hTU
    simp only [coe_filter, Set.mem_setOf_eq] at hT hU
    simp only at hTU
    rw [← insert_erase hT.2, ← insert_erase hU.2, hTU]
  have := card_le_card_of_injOn (fun T : Finset ι => T.erase p) hmaps hinj
  rw [card_powersetCard, card_erase_of_mem hp] at this
  exact this

-- If every `n`-subset of good points has its product in `S`, and (Cov) holds for `S`, then at least `|P|/D`
-- points are not good.
open Classical in
private lemma prod_lemma {ι G₂ : Type} [CommGroup G₂] (P : Finset ι) (b : ι → G₂) (n : ℕ) (hn : 1 ≤ n)
    (hnP : n ≤ P.card) (D η : ℝ) (hD : 0 < D) (hnDη : (n : ℝ) / D + η ≤ 1) (S : Finset G₂)
    (hS : (((P.powersetCard n).filter fun T => (∏ p ∈ T, b p) ∈ S).card : ℝ) ≤ η * (P.card.choose n : ℝ))
    (good : ι → Prop)
    (hgood : ∀ T ∈ P.powersetCard n, (∀ p ∈ T, good p) → (∏ p ∈ T, b p) ∈ S) :
    (P.card : ℝ) ≤ D * ((P.filter fun p => ¬ good p).card : ℝ) := by
  by_contra hlt
  push Not at hlt
  set N := P.card with hN
  set Bd := P.filter fun p => ¬ good p with hBd
  have hN1 : 1 ≤ N := le_trans hn hnP
  have hCpos : 0 < N.choose n := Nat.choose_pos hnP
  have hC'pos : 0 < (N - 1).choose (n - 1) := Nat.choose_pos (by omega)
  have hid : N * (N - 1).choose (n - 1) = N.choose n * n := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
    rwa [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hn] at h
  -- split the n-subsets
  have hsplit := card_filter_add_card_filter_not (s := P.powersetCard n) (fun T => ∀ x ∈ T, good x)
  rw [card_powersetCard] at hsplit
  have hgoodc : ((P.powersetCard n).filter fun T => ∀ x ∈ T, good x).card ≤
      ((P.powersetCard n).filter fun T => (∏ p ∈ T, b p) ∈ S).card := by
    apply card_le_card
    intro T hT
    rw [mem_filter] at hT ⊢
    exact ⟨hT.1, hgood T hT.1 hT.2⟩
  have hbadc : ((P.powersetCard n).filter fun T => ¬ ∀ x ∈ T, good x).card ≤
      Bd.card * (N - 1).choose (n - 1) := by
    have hsub : (P.powersetCard n).filter (fun T => ¬ ∀ x ∈ T, good x) ⊆
        Bd.biUnion (fun q => (P.powersetCard n).filter fun T => q ∈ T) := by
      intro T hT
      rw [mem_filter] at hT
      obtain ⟨hTP, hT⟩ := hT
      push Not at hT
      obtain ⟨x, hxT, hx⟩ := hT
      rw [mem_biUnion]
      refine ⟨x, ?_, ?_⟩
      · rw [hBd, mem_filter]
        exact ⟨(mem_powersetCard.mp hTP).1 hxT, hx⟩
      · rw [mem_filter]; exact ⟨hTP, hxT⟩
    calc _ ≤ (Bd.biUnion (fun q => (P.powersetCard n).filter fun T => q ∈ T)).card := card_le_card hsub
      _ ≤ ∑ q ∈ Bd, ((P.powersetCard n).filter fun T => q ∈ T).card := card_biUnion_le
      _ ≤ ∑ q ∈ Bd, (N - 1).choose (n - 1) := by
          apply sum_le_sum
          intro q hq
          exact card_contain_le P n q (mem_filter.mp hq).1
      _ = Bd.card * (N - 1).choose (n - 1) := by rw [sum_const, smul_eq_mul]
  -- reals
  have hC0 : (0 : ℝ) ≤ (N.choose n : ℝ) := Nat.cast_nonneg _
  have hC'posR : (0 : ℝ) < ((N - 1).choose (n - 1) : ℝ) := by exact_mod_cast hC'pos
  have h1 : (N.choose n : ℝ) ≤ η * (N.choose n : ℝ) + (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) := by
    have e : (N.choose n : ℝ) = (((P.powersetCard n).filter fun T => ∀ x ∈ T, good x).card : ℝ) +
        (((P.powersetCard n).filter fun T => ¬ ∀ x ∈ T, good x).card : ℝ) := by
      exact_mod_cast hsplit.symm
    have hg : (((P.powersetCard n).filter fun T => ∀ x ∈ T, good x).card : ℝ) ≤ η * (N.choose n : ℝ) :=
      le_trans (by exact_mod_cast hgoodc) hS
    have hb : (((P.powersetCard n).filter fun T => ¬ ∀ x ∈ T, good x).card : ℝ) ≤
        (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) := by exact_mod_cast hbadc
    linarith
  have hid' : (N : ℝ) * ((N - 1).choose (n - 1) : ℝ) = (n : ℝ) * (N.choose n : ℝ) := by
    have : ((N * (N - 1).choose (n - 1) : ℕ) : ℝ) = ((N.choose n * n : ℕ) : ℝ) := by rw [hid]
    push_cast at this; linarith
  have h2 : D * (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) < (N : ℝ) * ((N - 1).choose (n - 1) : ℝ) :=
    mul_lt_mul_of_pos_right hlt hC'posR
  have h4 : (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) * D < (n : ℝ) * (N.choose n : ℝ) := by
    calc (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) * D
        = D * (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) := by ring
      _ < (N : ℝ) * ((N - 1).choose (n - 1) : ℝ) := h2
      _ = (n : ℝ) * (N.choose n : ℝ) := hid'
  have h5 : (Bd.card : ℝ) * ((N - 1).choose (n - 1) : ℝ) < (n : ℝ) / D * (N.choose n : ℝ) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD]; exact h4
  have h6 : (n : ℝ) / D * (N.choose n : ℝ) + η * (N.choose n : ℝ) ≤ (N.choose n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hnDη hC0
    rw [add_mul, one_mul] at this
    exact this
  linarith

end P246xNoncon

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_noncon {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (m₁ n : ℕ) (D R η : ℝ)
    (hm₁ : ∀ g : G₁ × G₂ × G₃ × H, g.2.1 = 1 → g ^ m₁ = 1)
    (hcop : Nat.Coprime (Fintype.card G₂) m₁)
    (hn : 1 ≤ n) (hnP : n ≤ P.card) (hD : 0 < D) (hR : 1 ≤ R) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hlamR : 4 * (n : ℝ) * m₁ * R ≤ lam ^ 2)
    (hNC : ∀ ξ : G₂ →* ℂ, ξ ≠ 1 → ∀ s : ℕ, s.Prime → (s : ℝ) < R → ξ ^ s = 1 →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ξ (a p).2.1 ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset G₂, R * (S.card : ℝ) ≤ Fintype.card G₂ →
      (((P.powersetCard n).filter fun T => (∏ p ∈ T, (a p).2.1) ∈ S).card : ℝ) ≤
        η * (P.card.choose n : ℝ)) :
    ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2))).card : ℝ) := by
  intro χ hχ
  set c := Real.cos (1 / (2 * lam ^ 2)) with hc
  -- the restriction of χ to G₂
  let emb : G₂ →* G₁ × G₂ × G₃ × H := (MonoidHom.inr G₁ (G₂ × G₃ × H)).comp (MonoidHom.inl G₂ (G₃ × H))
  have hemb : ∀ x : G₂, emb x = (1, x, 1, 1) := fun x => rfl
  let ξ : G₂ →* ℂ := χ.comp emb
  have hξ : ∀ x : G₂, ξ x = χ (1, x, 1, 1) := fun x => rfl
  let ξ2 : G₂ →* ℂ := ξ ^ m₁
  have hξ2 : ∀ x : G₂, ξ2 x = ξ x ^ m₁ := fun x => MonoidHom.pow_apply ξ m₁ x
  -- χ(a p)^m₁ = ξ2(b p)
  have hsplitp : ∀ p, χ (a p) ^ m₁ = ξ2 (a p).2.1 := by
    intro p
    set rest : G₁ × G₂ × G₃ × H := ((a p).1, 1, (a p).2.2.1, (a p).2.2.2) with hrest
    have hap : a p = rest * emb (a p).2.1 := by
      rw [hemb, hrest]
      ext <;> simp
    have hrest1 : rest ^ m₁ = 1 := hm₁ rest (by rw [hrest])
    have hχap : χ (a p) = χ rest * ξ (a p).2.1 := by
      have := congrArg χ hap
      rw [this, map_mul]; rfl
    have hr1 : χ rest ^ m₁ = 1 := by rw [← map_pow, hrest1, map_one]
    rw [hχap, mul_pow, hr1, one_mul, hξ2]
  -- norms
  have hnorm : ∀ g, ‖χ g‖ = 1 := by
    intro g
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (G₁ × G₂ × G₃ × H))
    · rw [← map_pow, pow_card_eq_one, map_one]
    · exact Fintype.card_ne_zero
  -- ξ2 ≠ 1
  obtain ⟨x₀, hx₀⟩ := hχ
  have hξ2x₀ : ξ2 x₀ ≠ 1 := by
    intro h
    rw [hξ2] at h
    have hcard : ξ x₀ ^ Fintype.card G₂ = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    have := pow_gcd_eq_one.mpr ⟨hcard, h⟩
    rw [hcop.gcd_eq_one, pow_one, hξ] at this
    exact hx₀ this
  have hm₁pos : 0 < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h0 | h0
    · exfalso; apply hξ2x₀; rw [hξ2, h0, pow_zero]
    · exact h0
  have hlam2 : (4 : ℝ) ≤ lam ^ 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁pos
    have : (1 : ℝ) ≤ (n : ℝ) * m₁ * R := by
      have := mul_le_mul h1 h2 zero_le_one (by linarith)
      have := mul_le_mul this hR zero_le_one (by positivity)
      linarith
    linarith
  have hlam2pos : (0 : ℝ) < lam ^ 2 := by linarith
  -- the character facts for ξ2
  set θ : ℝ := (n : ℝ) * m₁ / lam ^ 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  obtain ⟨arcA, arcB, arcC, arcD⟩ := LarsenShiftedCarmichael.p246x_arc ξ2 θ hθ0
  set r := (Finset.univ.image ξ2).card with hr
  have hrpos : 0 < r := by
    rw [hr, card_pos]; exact ⟨ξ2 1, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨root1, root2⟩ := LarsenShiftedCarmichael.p246x_root
  have hcpos : 0 ≤ 1 / (2 * lam ^ 2) := by positivity
  rcases lt_or_ge (r : ℝ) (4 * R) with hr4 | hr4
  · -- Case A: few values
    have hr2 : 2 ≤ r := by
      by_contra h
      have hr1 : r = 1 := by omega
      apply hξ2x₀
      have := arcA x₀
      rw [hr1, pow_one] at this
      exact this
    set s := r.minFac with hs
    have hsprime : s.Prime := Nat.minFac_prime (by omega)
    have hsdvd : s ∣ r := Nat.minFac_dvd r
    let ξ1 : G₂ →* ℂ := ξ2 ^ (r / s)
    have hξ1 : ∀ x, ξ1 x = ξ2 x ^ (r / s) := fun x => MonoidHom.pow_apply ξ2 (r / s) x
    have hξ1s : ξ1 ^ s = 1 := by
      ext x
      rw [MonoidHom.pow_apply, hξ1, ← pow_mul, Nat.div_mul_cancel hsdvd, MonoidHom.one_apply]
      exact arcA x
    have hξ1ne : ξ1 ≠ 1 := by
      intro h
      have hall : ∀ g, ξ2 g ^ (r / s) = 1 := by
        intro g; rw [← hξ1, h, MonoidHom.one_apply]
      have hrs : 0 < r / s := Nat.div_pos (Nat.le_of_dvd hrpos hsdvd) hsprime.pos
      have := arcC (r / s) hrs hall
      have : r / s < r := Nat.div_lt_self hrpos hsprime.one_lt
      omega
    -- at least |P|/D points with ξ1(b p) ≠ 1
    have hcount : (P.card : ℝ) ≤ D * ((P.filter fun p => ξ1 (a p).2.1 ≠ 1).card : ℝ) := by
      rcases lt_or_ge (s : ℝ) R with hsR | hsR
      · exact hNC ξ1 hξ1ne s hsprime hsR hξ1s
      · -- the kernel of ξ1 is small
        obtain ⟨arcA', arcB', _, _⟩ := LarsenShiftedCarmichael.p246x_arc ξ1 0 le_rfl
        set r' := (Finset.univ.image ξ1).card with hr'
        have hr'pos : 0 < r' := by
          rw [hr', card_pos]; exact ⟨ξ1 1, mem_image_of_mem _ (mem_univ _)⟩
        have hsr' : s ∣ r' := by
          by_contra hnd
          have hcop' : Nat.Coprime s r' := (Nat.Prime.coprime_iff_not_dvd hsprime).mpr hnd
          apply hξ1ne
          ext x
          have h1 : ξ1 x ^ s = 1 := by
            have := congrArg (fun f : G₂ →* ℂ => f x) hξ1s
            simpa [MonoidHom.pow_apply] using this
          have h2 : ξ1 x ^ r' = 1 := arcA' x
          have := pow_gcd_eq_one.mpr ⟨h1, h2⟩
          rw [hcop'.gcd_eq_one, pow_one] at this
          rw [this, MonoidHom.one_apply]
        have hsle : (s : ℝ) ≤ r' := by exact_mod_cast Nat.le_of_dvd hr'pos hsr'
        set K1 := Finset.univ.filter fun g : G₂ => ξ1 g = 1 with hK1
        have hK1card : R * (K1.card : ℝ) ≤ Fintype.card G₂ := by
          have : ((K1.card * r' : ℕ) : ℝ) = (Fintype.card G₂ : ℝ) := by exact_mod_cast arcB'
          push_cast at this
          have hK0 : (0 : ℝ) ≤ K1.card := Nat.cast_nonneg _
          nlinarith
        apply P246xNoncon.prod_lemma P (fun p => (a p).2.1) n hn hnP D η hD hnDη K1 (hCov K1 hK1card)
          (fun p => ξ1 (a p).2.1 = 1)
        intro T _ hT
        rw [hK1, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [map_prod]
        exact prod_eq_one hT
    -- those points are good
    have hsubset : P.filter (fun p => ξ1 (a p).2.1 ≠ 1) ⊆ P.filter (fun p => ‖1 + χ (a p)‖ / 2 ≤ c) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hne2 : ξ2 (a p).2.1 ≠ 1 := by
        intro h; apply hp.2; rw [hξ1, h, one_pow]
      have hne : χ (a p) ≠ 1 := by
        intro h; apply hne2; rw [← hsplitp p, h, one_pow]
      have hpow : χ (a p) ^ (m₁ * r) = 1 := by
        rw [pow_mul, hsplitp p]; exact arcA _
      have hNpos : 0 < m₁ * r := Nat.mul_pos hm₁pos hrpos
      have h1 := root1 (χ (a p)) (m₁ * r) hNpos hpow hne
      have hNle : ((m₁ * r : ℕ) : ℝ) ≤ lam ^ 2 := by
        push_cast
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hm0 : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
        have : (m₁ : ℝ) * r ≤ 4 * m₁ * R := by nlinarith
        nlinarith
      have hNposR : (0 : ℝ) < ((m₁ * r : ℕ) : ℝ) := by exact_mod_cast hNpos
      have h2 : c ≥ Real.cos (Real.pi / ((m₁ * r : ℕ) : ℝ)) := by
        rw [hc]
        apply Real.cos_le_cos_of_nonneg_of_le_pi hcpos
        · rw [div_le_iff₀ hNposR]
          have : (1 : ℝ) ≤ ((m₁ * r : ℕ) : ℝ) := by exact_mod_cast hNpos
          nlinarith [Real.pi_gt_three]
        · rw [div_le_div_iff₀ (by positivity) hNposR]
          have hpi := Real.pi_gt_three
          nlinarith
      linarith
    calc (P.card : ℝ) ≤ D * ((P.filter fun p => ξ1 (a p).2.1 ≠ 1).card : ℝ) := hcount
      _ ≤ D * ((P.filter fun p => ‖1 + χ (a p)‖ / 2 ≤ c).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact_mod_cast card_le_card hsubset
  · -- Case B: many values; arcs
    set S := Finset.univ.filter fun g : G₂ => ∃ φ : ℝ, |φ| ≤ θ ∧ ξ2 g = Complex.exp (φ * Complex.I) with hS
    have hSsmall : R * (S.card : ℝ) ≤ Fintype.card G₂ := by
      have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
      have hRθ : R * θ ≤ 1 / 4 := by
        rw [hθ, mul_div_assoc', div_le_iff₀ hlam2pos]; nlinarith
      have hpi := Real.pi_gt_three
      have hG : (0 : ℝ) ≤ Fintype.card G₂ := Nat.cast_nonneg _
      have hD' := arcD
      -- R |S| r ≤ R |G₂| (r θ/π + 2) ≤ |G₂| r
      have hkey : R * ((r : ℝ) * θ / Real.pi + 2) ≤ r := by
        have h1 : R * ((r : ℝ) * θ / Real.pi) = (r : ℝ) * (R * θ) / Real.pi := by ring
        have h2 : (r : ℝ) * (R * θ) / Real.pi ≤ (r : ℝ) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        nlinarith
      have h3 : R * (S.card : ℝ) * r ≤ (Fintype.card G₂ : ℝ) * r := by
        calc R * (S.card : ℝ) * r = R * ((S.card : ℝ) * r) := by ring
          _ ≤ R * ((Fintype.card G₂ : ℝ) * ((r : ℝ) * θ / Real.pi + 2)) :=
              mul_le_mul_of_nonneg_left hD' (by linarith)
          _ = (Fintype.card G₂ : ℝ) * (R * ((r : ℝ) * θ / Real.pi + 2)) := by ring
          _ ≤ (Fintype.card G₂ : ℝ) * r := mul_le_mul_of_nonneg_left hkey hG
      exact le_of_mul_le_mul_right h3 hrR
    have hβ1 : 1 / (2 * lam ^ 2) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hmain := P246xNoncon.prod_lemma P (fun p => (a p).2.1) n hn hnP D η hD hnDη S (hCov S hSsmall)
      (fun p => c < ‖1 + χ (a p)‖ / 2) (by
        intro T hT hgood
        have hTn : T.card = n := (mem_powersetCard.mp hT).2
        have hφ : ∀ p, p ∈ T → ∃ φ : ℝ, |φ| < 2 * (1 / (2 * lam ^ 2)) ∧ χ (a p) = Complex.exp (φ * Complex.I) :=
          fun p hp => root2 (χ (a p)) (1 / (2 * lam ^ 2)) (hnorm _) hcpos hβ1 (hgood p hp)
        choose! φf hφf1 hφf2 using hφ
        rw [hS, mem_filter]
        refine ⟨mem_univ _, ∑ p ∈ T, (m₁ : ℝ) * φf p, ?_, ?_⟩
        · calc |∑ p ∈ T, (m₁ : ℝ) * φf p| ≤ ∑ p ∈ T, |(m₁ : ℝ) * φf p| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ p ∈ T, (m₁ : ℝ) * (1 / lam ^ 2) := by
                apply sum_le_sum
                intro p hp
                rw [abs_mul, Nat.abs_cast]
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                have := hφf1 p hp
                have e : 2 * (1 / (2 * lam ^ 2)) = 1 / lam ^ 2 := by field_simp
                rw [e] at this; exact this.le
            _ = θ := by rw [sum_const, hTn, nsmul_eq_mul, hθ]; field_simp
        · rw [map_prod]
          have : ∀ p ∈ T, ξ2 (a p).2.1 = Complex.exp ((((m₁ : ℝ) * φf p : ℝ) : ℂ) * Complex.I) := by
            intro p hp
            rw [← hsplitp p, hφf2 p hp, ← Complex.exp_nat_mul]
            congr 1; push_cast; ring
          rw [prod_congr rfl this, ← Complex.exp_sum]
          congr 1
          push_cast
          rw [sum_mul])
    calc (P.card : ℝ) ≤ D * ((P.filter fun p => ¬ (c < ‖1 + χ (a p)‖ / 2)).card : ℝ) := hmain
      _ = D * ((P.filter fun p => ‖1 + χ (a p)‖ / 2 ≤ c).card : ℝ) := by
        congr 3
        ext p
        simp only [mem_filter, not_lt]
