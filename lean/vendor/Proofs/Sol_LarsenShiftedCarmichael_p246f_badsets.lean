/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_badsets`, Prove2Me theorem b61e196f-62e9-5413-be89-36a577daddc2
  https://prove2.me/theorems/b61e196f-62e9-5413-be89-36a577daddc2
Submission d7408ac1-800d-4206-bec8-46ff53c68a69 by vincentmele,
  submitted 2026-12-30 05:19 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_badsets`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_ncsmall
import Theorems.Thm_LarsenShiftedCarmichael_p246x_cover
import Theorems.Thm_LarsenShiftedCarmichael_p246z_lemma_4_6
/-! The three bad sets of moduli. Take `x₀ := max(x₁, 8)`, with `x₁` from `p246f_ncsmall` for
`(ι, c, C, ε) = (ι, 1/200, 2, 1)`; then `log x > 1` and `log log x > 0`.
* `E₁`: the moduli failing (NC); at most `x / log² x` by `p246f_ncsmall`.
* `E₂`: the exceptional set of `p246z_lemma_4_6` with `z = x^ι`, `t = ⌊1/ι⌋` (`x < z^{t+1}` as `ι(⌊1/ι⌋ + 1) > 1`);
  at most `x / log² x`.
* `E₃`: the moduli with a covering set `S` (`R|S| ≤ k`, `η|B| ≤ #{b ∈ B : b mod k ∈ S}`) for
  `B = {∏T : T ⊆ C, |T| = n}`, `R = log x (log log x)³/ℓ₀`, `η = (log log x)^{-1/2}`, `Bb = x^{2n} + 1`. Products of
  distinct sets of primes are distinct, so `|B| = C(|C|, n) ≥ |K|`; every `b ∈ B` has `0 < b ≤ x^{2n} < Bb`; and
  `Bb^{log 2/log z} ≤ (x^{2n+1})^{log 2/(ι log x)} = 2^{(2n+1)/ι}`. So `p246x_cover` gives
  `|E₃| η² |B|² R ≤ x (|B|² + 2^{(2n+1)/ι} |B|²)`, that is `|E₃| ≤ (1 + 2^{(2n+1)/ι}) ℓ₀ x/(log x (log log x)²)`.
`E := E₁ ∪ E₂ ∪ E₃`. -/

namespace P246fBadsets

/-- The elements of `K` satisfying `P` form a subset of `K`, outside which `P` fails. -/
private lemma ex_of_filter (K : Finset ℕ) (P : ℕ → Prop) {d : DecidablePred P} (b : ℝ)
    (h : ((@Finset.filter ℕ P d K).card : ℝ) ≤ b) :
    ∃ E ⊆ K, (E.card : ℝ) ≤ b ∧ ∀ k ∈ K, k ∉ E → ¬ P k := by
  refine ⟨@Finset.filter ℕ P d K, Finset.filter_subset _ _, h, ?_⟩
  intro k hk hkE hP
  exact hkE (Finset.mem_filter.2 ⟨hk, hP⟩)

/-- Products of `n`-sets of primes are distinct. -/
private lemma card_image_prod (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (n : ℕ) :
    ((C.powersetCard n).image fun T => ∏ p ∈ T, p).card = C.card.choose n := by
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro T₁ h₁ T₂ h₂ heq
  have h₁' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 h₁)).1
  have h₂' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 h₂)).1
  have heq' : ∏ p ∈ T₁, p = ∏ p ∈ T₂, p := heq
  have e1 := Nat.primeFactors_prod (fun p hp => hC p (h₁' hp))
  have e2 := Nat.primeFactors_prod (fun p hp => hC p (h₂' hp))
  calc T₁ = (∏ p ∈ T₁, p).primeFactors := e1.symm
    _ = (∏ p ∈ T₂, p).primeFactors := by rw [heq']
    _ = T₂ := e2

/-- Every product of an `n`-set of primes in `(x, x²]` lies in `(0, x^{2n} + 1)`. -/
private lemma prod_bound (C : Finset ℕ) (x : ℝ) (n : ℕ)
    (hC : ∀ p ∈ C, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ (2 : ℝ)) :
    ∀ b ∈ (C.powersetCard n).image (fun T => ∏ p ∈ T, p), 0 < b ∧ (b : ℝ) < x ^ (2 * n) + 1 := by
  intro b hb
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hb
  rw [Finset.mem_powersetCard] at hT
  refine ⟨Finset.prod_pos fun p hp => (hC p (hT.1 hp)).1.pos, ?_⟩
  have h1 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ∏ _p ∈ T, x ^ 2 := by
    rw [Nat.cast_prod]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      rw [← Real.rpow_two]
      exact (hC p (hT.1 hp)).2.2
  rw [Finset.prod_const, hT.2, ← pow_mul] at h1
  linarith

/-- `(x^{2n} + 1)^{log 2 / log x^ι} ≤ 2^{(2n+1)/ι}` for `x ≥ 2`. -/
private lemma exp_bound (x ι : ℝ) (n : ℕ) (hx : 2 ≤ x) (hι : 0 < ι) :
    (x ^ (2 * n) + 1) ^ (Real.log 2 / Real.log (x ^ ι)) ≤ (2 : ℝ) ^ ((2 * n + 1 : ℝ) / ι) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have he : 0 ≤ Real.log 2 / Real.log (x ^ ι) := by
    rw [Real.log_rpow hx0]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hι.le hlx.le)
  have h1 : x ^ (2 * n) + 1 ≤ x ^ (2 * n + 1) := by
    have : 1 ≤ x ^ (2 * n) := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith
  calc (x ^ (2 * n) + 1) ^ (Real.log 2 / Real.log (x ^ ι))
      ≤ (x ^ (2 * n + 1)) ^ (Real.log 2 / Real.log (x ^ ι)) :=
        Real.rpow_le_rpow (by positivity) h1 he
    _ = (2 : ℝ) ^ ((2 * n + 1 : ℝ) / ι) := by
        rw [Real.log_rpow hx0, Real.rpow_def_of_pos (pow_pos hx0 _),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_pow]
        congr 1
        push_cast
        field_simp

/-- The division step of the covering bound. -/
private lemma cover_arith (Ec Kc Bc x Y P η R : ℝ)
    (hcov : Ec * (η ^ 2 * Bc ^ 2 * R) ≤ x * (Kc * Bc + Y * Bc ^ 2)) (hB : 0 < Bc) (hKB : Kc ≤ Bc)
    (hYP : Y ≤ P) (hx : 0 ≤ x) (hηR : 0 < η ^ 2 * R) : Ec ≤ x * (1 + P) / (η ^ 2 * R) := by
  rw [le_div_iff₀ hηR]
  have h1 : x * (Kc * Bc + Y * Bc ^ 2) ≤ x * ((1 + P) * Bc ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hx
    nlinarith [mul_le_mul_of_nonneg_right hKB hB.le, mul_le_mul_of_nonneg_right hYP (sq_nonneg Bc)]
  have h2 : Ec * (η ^ 2 * R) * Bc ^ 2 ≤ x * (1 + P) * Bc ^ 2 :=
    calc Ec * (η ^ 2 * R) * Bc ^ 2 = Ec * (η ^ 2 * Bc ^ 2 * R) := by ring
      _ ≤ x * (Kc * Bc + Y * Bc ^ 2) := hcov
      _ ≤ x * ((1 + P) * Bc ^ 2) := h1
      _ = x * (1 + P) * Bc ^ 2 := by ring
  exact le_of_mul_le_mul_right h2 (pow_pos hB 2)

/-- `x(1 + P)/(η² R) = (1 + P) ℓ x/(log x L²)` for `η = L^{-1/2}`, `R = log x L³/ℓ`. -/
private lemma final_eq (x lx L l P : ℝ) (hlx : 0 < lx) (hL : 0 < L) (hl : 0 < l) :
    x * (1 + P) / ((Real.sqrt L)⁻¹ ^ 2 * (lx * L ^ 3 / l)) = (1 + P) * l * x / (lx * L ^ 2) := by
  rw [inv_pow, Real.sq_sqrt hL.le]
  field_simp

end P246fBadsets

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_badsets (ι : ℝ) (hι : 0 < ι) (n : ℕ) (hn : 1 ≤ n) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (C K : Finset ℕ) (J a Hmax M j ℓ₀ : ℕ) (Bf : Finset ℕ → Finset ℕ),
      (∀ p ∈ C, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ (2 : ℝ)) → x ^ ((1 : ℝ) / 200) ≤ (C.card : ℝ) →
      (∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) ∧
        2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax) →
      0 < J → J ≤ C.card → (∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M) →
      Hmax ^ 2 * J ^ 4 < C.card → 1 ≤ j → 4 * j ≤ J ^ 2 → (M : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j →
      32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (M : ℝ) ^ 2 →
      16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
        ((C.card : ℝ) / J) ^ a →
      n ≤ C.card → (K.card : ℝ) ≤ (C.card.choose n : ℝ) → 0 < ℓ₀ →
      ∃ E ⊆ K, (E.card : ℝ) ≤ 2 * x / Real.log x ^ 2 +
          (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x / (Real.log x * Real.log (Real.log x) ^ 2) ∧
        ∀ k ∈ K, k ∉ E →
          (∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 →
            ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ r = 1 → ∀ z : ℂ,
              (C.card : ℝ) ≤ Real.log x * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ)) ∧
          (∀ S ⊆ Finset.range k,
            Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k →
            ((((C.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
              (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
          (∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
            (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
            ∃ mo : ℕ, Odd mo ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ mo ≡ τ ^ mo [MOD k]) := by
  obtain ⟨x₁, hx₁⟩ := LarsenShiftedCarmichael.p246f_ncsmall ι ((1 : ℝ) / 200) 2 hι (by norm_num) 1 one_pos
  refine ⟨max x₁ 8, ?_⟩
  intro x hx C K J a Hmax M j ℓ₀ Bf hC hCc hK hJ hJC hBf hN hj hjJ hM4 hM2 hRj hnC hKB hℓ₀
  have hx8 : 8 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    have h := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) < 8 by norm_num]
  have hlog0 : 0 < Real.log x := by linarith
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hlog1
  have hKev : ∀ k ∈ K, Even k := fun k hk => by
    have := (hK k hk).2.2.1
    rw [Nat.even_iff]
    omega
  -- the (NC) bad set
  have hNC := hx₁ x (le_trans (le_max_left _ _) hx) C K hC hCc
    (fun k hk => ⟨(hK k hk).1, (hK k hk).2.1, hKev k hk, (hK k hk).2.2.2.1⟩)
  obtain ⟨E₁, hE₁K, hE₁c, hE₁⟩ := P246fBadsets.ex_of_filter K _ _ hNC
  -- the bad set of Lemma 4.6
  have hxz : x < (x ^ ι) ^ (⌊1 / ι⌋₊ + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    have h1 : 1 < ι * ((⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (1 / ι)
      push_cast
      calc (1 : ℝ) = ι * (1 / ι) := (mul_one_div_cancel hι.ne').symm
        _ < ι * (⌊1 / ι⌋₊ + 1) := mul_lt_mul_of_pos_left this hι
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ < x ^ (ι * ((⌊1 / ι⌋₊ + 1 : ℕ) : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hx1 h1
  obtain ⟨E₂, hE₂K, hE₂c, hE₂⟩ := LarsenShiftedCarmichael.p246z_lemma_4_6 x (x ^ ι) ⌊1 / ι⌋₊ J a j Hmax M
    C K Bf hx8 (Real.one_le_rpow hx1.le hι.le) hxz (fun p hp => ⟨(hC p hp).1, (hC p hp).2.1⟩) hJ hJC hBf
    (fun k hk => ⟨(hK k hk).2.1, (hK k hk).2.2.1, (hK k hk).2.2.2.1, (hK k hk).2.2.2.2⟩) hN hj hjJ hM4 hM2 hRj
  -- the covering bad set
  set B := (C.powersetCard n).image fun T => ∏ p ∈ T, p with hBdef
  have hBcard : B.card = C.card.choose n := P246fBadsets.card_image_prod C (fun p hp => (hC p hp).1) n
  have hBpos : (0 : ℝ) < B.card := by
    rw [hBcard]
    exact_mod_cast Nat.choose_pos hnC
  have hKB' : (K.card : ℝ) ≤ B.card := by
    rw [hBcard]
    exact hKB
  have hBb : ∀ b ∈ B, 0 < b ∧ (b : ℝ) < x ^ (2 * n) + 1 := P246fBadsets.prod_bound C x n hC
  have hR : 0 < Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ :=
    div_pos (mul_pos hlog0 (pow_pos hLL 3)) (by exact_mod_cast hℓ₀)
  have hη : 0 < (Real.sqrt (Real.log (Real.log x)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hLL)
  have hηR : 0 < (Real.sqrt (Real.log (Real.log x)))⁻¹ ^ 2 * (Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀) :=
    mul_pos (pow_pos hη 2) hR
  have hcov := LarsenShiftedCarmichael.p246x_cover (x ^ ι) (Real.one_lt_rpow hx1 hι) K B
    (fun k hk => ⟨(hK k hk).1, hKev k hk, (hK k hk).2.2.2.1⟩) (x ^ (2 * n) + 1) hBb x _ _ hx0.le
    (fun k hk => (hK k hk).2.1) hR hη
  have hEb := P246fBadsets.cover_arith _ _ _ _ _ _ _ _ hcov hBpos hKB'
    (P246fBadsets.exp_bound x ι n (by linarith) hι) hx0.le hηR
  rw [P246fBadsets.final_eq x _ _ _ _ hlog0 hLL (by exact_mod_cast hℓ₀)] at hEb
  obtain ⟨E₃, hE₃K, hE₃c, hE₃⟩ := P246fBadsets.ex_of_filter K _ _ hEb
  -- assembly
  refine ⟨E₁ ∪ E₂ ∪ E₃, Finset.union_subset (Finset.union_subset hE₁K hE₂K) hE₃K, ?_, ?_⟩
  · have hc : ((E₁ ∪ E₂ ∪ E₃).card : ℝ) ≤ E₁.card + E₂.card + E₃.card := by
      have := (Finset.card_union_le (E₁ ∪ E₂) E₃).trans
        (Nat.add_le_add_right (Finset.card_union_le E₁ E₂) _)
      exact_mod_cast this
    have : (2 : ℝ) * x / Real.log x ^ 2 = 1 * x / Real.log x ^ 2 + x / Real.log x ^ 2 := by ring
    linarith
  · intro k hk hkE
    have hk1 : k ∉ E₁ := fun h => hkE (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hk2 : k ∉ E₂ := fun h => hkE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hk3 : k ∉ E₃ := fun h => hkE (Finset.mem_union_right _ h)
    refine ⟨?_, ?_, hE₂ k hk hk2⟩
    · intro r hr hr3 hrl χ hχ hχr z
      by_contra hlt
      push_neg at hlt
      exact hE₁ k hk hk1 ⟨r, hr, hr3, hrl, χ, hχ, hχr, z, hlt⟩
    · intro S hS hSk
      by_contra hlt
      push_neg at hlt
      exact hE₃ k hk hk3 ⟨S, hS, hSk, hlt⟩
