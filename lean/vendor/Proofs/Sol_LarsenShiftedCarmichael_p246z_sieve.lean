/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_sieve`, Prove2Me theorem b77a2762-90b7-55b4-b4e7-dd2177712028
  https://prove2.me/theorems/b77a2762-90b7-55b4-b4e7-dd2177712028
Submission ae76bd85-66c1-417d-8288-9681b38d1d38 by vincentmele,
  submitted 2026-12-30 03:12 UTC, accepted 2026-12-30 03:16 UTC.
Statement by vincentmele, published 2026-12-30 03:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_sieve`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246z_quad_amplify

/-!
Counting the moduli `k ≡ 2 (4)` that have a divisor `q ∈ 𝒬`, where each `q` is "bad" for the weighted family `𝔅`.
Each `q` has at most `x/(2q)` multiples `k`. If there were more than `x/log²x` such `k`, then `∑_{q∈𝒬} 1/q > 2/log²x`,
and since `𝒬 ⊆ (z, x]` meets at most `log₂ x + 1 ≤ 2 log x` dyadic ranges `[2^i, 2^{i+1})`, some range holds at least
`2^i/log³x` elements of `𝒬`. Amplification (`p246z_quad_amplify`) with `Y₀ = 2^{i+1}` bounds
`C(n, j) ≤ (jt+1)^{tj}(4(Y₀^j+1)/R + 16M²)`, while `C(n, j) ≥ (n/j)^j`; the hypotheses make the two incompatible.
-/

open Finset LarsenShiftedCarmichael

namespace P246zSieve

/-- `C(f, k) nᵏ ≤ C(n, k) fᵏ` for `f ≤ n`. -/
private lemma choose_mul_pow_le (f n : ℕ) (hfn : f ≤ n) (k : ℕ) :
    f.choose k * n ^ k ≤ n.choose k * f ^ k := by
  have key : ∀ k : ℕ, f.descFactorial k * n ^ k ≤ n.descFactorial k * f ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : (f - k) * n ≤ (n - k) * f := by
        rcases le_or_gt k f with hkf | hkf
        · have e1 : (f - k) * n = f * n - k * n := Nat.sub_mul f k n
          have e2 : (n - k) * f = n * f - k * f := Nat.sub_mul n k f
          rw [e1, e2, mul_comm n f]
          have : k * f ≤ k * n := Nat.mul_le_mul_left k hfn
          omega
        · rw [Nat.sub_eq_zero_of_le hkf.le, zero_mul]; exact Nat.zero_le _
      calc (f - k) * f.descFactorial k * (n ^ k * n)
          = (f.descFactorial k * n ^ k) * ((f - k) * n) := by ring
        _ ≤ (n.descFactorial k * f ^ k) * ((n - k) * f) := Nat.mul_le_mul ih h1
        _ = (n - k) * n.descFactorial k * (f ^ k * f) := by ring
  have h := key k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  have : k.factorial * (f.choose k * n ^ k) ≤ k.factorial * (n.choose k * f ^ k) := by
    calc k.factorial * (f.choose k * n ^ k) = k.factorial * f.choose k * n ^ k := by ring
      _ ≤ k.factorial * n.choose k * f ^ k := h
      _ = k.factorial * (n.choose k * f ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left this hpos


private lemma choose_lower (n j : ℕ) (h : j ≤ n) : (n : ℝ) ^ j ≤ (j : ℝ) ^ j * (n.choose j : ℝ) := by
  have := choose_mul_pow_le j n h j
  rw [Nat.choose_self, one_mul, mul_comm] at this
  exact_mod_cast this

/-- the real-number contradiction -/
private lemma contra (X L M R P n : ℝ) (j : ℕ) (hj : 1 ≤ j) (hX : 1 ≤ X) (hL : 0 < L) (hP : 1 ≤ P) (hM1 : 1 ≤ M)
    (hXM : M ^ 4 ≤ X ^ j) (hM2 : 32 * ((j : ℝ) * L ^ 3 * P) ^ j < M ^ 2)
    (hR : 16 * (2 * (j : ℝ) * L ^ 3 * P) ^ j < R) (hn : X / L ^ 3 ≤ n)
    (hineq : n ^ j ≤ (j : ℝ) ^ j * P ^ j * (4 * ((2 * X) ^ j + 1) / R + 16 * M ^ 2)) : False := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set Λ : ℝ := ((j : ℝ) * L ^ 3 * P) ^ j with hΛ
  have hΛpos : 0 < Λ := by positivity
  have hRpos : 0 < R := lt_trans (by positivity) hR
  have hXpos : 0 < X := by linarith
  have hXj : 0 < X ^ j := by positivity
  have hL3 : 0 < L ^ 3 := by positivity
  have h1 : (X / L ^ 3) ^ j ≤ n ^ j := pow_le_pow_left₀ (by positivity) hn j
  have h2 : (X / L ^ 3) ^ j ≤ (j : ℝ) ^ j * P ^ j * (4 * ((2 * X) ^ j + 1) / R + 16 * M ^ 2) := h1.trans hineq
  have h2X : 1 ≤ (2 * X) ^ j := one_le_pow₀ (by linarith)
  have h3 : 4 * ((2 * X) ^ j + 1) / R ≤ 8 * (2 * X) ^ j / R := by
    apply div_le_div_of_nonneg_right _ hRpos.le
    nlinarith
  have h4 : X ^ j ≤ Λ * (8 * (2 * X) ^ j / R + 16 * M ^ 2) := by
    have e1 : (X / L ^ 3) ^ j * (L ^ 3) ^ j = X ^ j := by rw [← mul_pow, div_mul_cancel₀ _ hL3.ne']
    have e2 : (j : ℝ) ^ j * P ^ j * (L ^ 3) ^ j = Λ := by rw [hΛ, ← mul_pow, ← mul_pow]; ring
    have hLj : 0 < (L ^ 3) ^ j := by positivity
    calc X ^ j = (X / L ^ 3) ^ j * (L ^ 3) ^ j := e1.symm
      _ ≤ ((j : ℝ) ^ j * P ^ j * (4 * ((2 * X) ^ j + 1) / R + 16 * M ^ 2)) * (L ^ 3) ^ j :=
          mul_le_mul_of_nonneg_right h2 hLj.le
      _ = ((j : ℝ) ^ j * P ^ j * (L ^ 3) ^ j) * (4 * ((2 * X) ^ j + 1) / R + 16 * M ^ 2) := by ring
      _ = Λ * (4 * ((2 * X) ^ j + 1) / R + 16 * M ^ 2) := by rw [e2]
      _ ≤ Λ * (8 * (2 * X) ^ j / R + 16 * M ^ 2) := by gcongr
  -- first term
  have h5 : Λ * (8 * (2 * X) ^ j / R) < X ^ j / 2 := by
    have e3 : (2 * (j : ℝ) * L ^ 3 * P) ^ j = 2 ^ j * Λ := by
      rw [hΛ, ← mul_pow]; ring
    have e4 : (2 * X) ^ j = 2 ^ j * X ^ j := mul_pow _ _ _
    have : Λ * (8 * (2 * X) ^ j / R) = 8 * (2 ^ j * Λ) * X ^ j / R := by rw [e4]; ring
    rw [this, div_lt_iff₀ hRpos, ← e3]
    nlinarith
  -- second term
  have h6 : Λ * (16 * M ^ 2) < X ^ j / 2 := by
    have hM2' : 0 < M ^ 2 := by positivity
    have : 32 * Λ * M ^ 2 < M ^ 4 := by
      have := mul_lt_mul_of_pos_right hM2 hM2'
      nlinarith
    nlinarith
  nlinarith


/-- each odd `q` has at most `x / (2q)` multiples `k ≤ x` with `k ≡ 2 (4)` -/
private lemma count_mult (x : ℝ) (hx : 0 ≤ x) (q : ℕ) (hq : Odd q) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k)).card : ℝ) ≤ x / (2 * q) := by
  have hqpos : 0 < q := hq.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hmap : ∀ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k), 2 * q ∣ k := by
    intro k hk
    rw [mem_filter] at hk
    have h2 : 2 ∣ k := by omega
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rintro ⟨c, hc⟩; rcases hq with ⟨d, hd⟩; omega))
      h2 hk.2.2
  · have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k)).card ≤
        (Finset.Icc 1 ⌊x / (2 * q)⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun k => k / (2 * q))
      · intro k hk
        have hk' := hk
        rw [Finset.mem_coe, mem_filter, mem_Icc] at hk'
        rw [Finset.mem_coe, mem_Icc]
        obtain ⟨c, hc⟩ := hmap k hk
        have hcpos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0] at hc; omega
          · exact h0
        have hdiv : k / (2 * q) = c := by rw [hc]; exact Nat.mul_div_cancel_left _ (by positivity)
        show 1 ≤ k / (2 * q) ∧ k / (2 * q) ≤ ⌊x / (2 * q)⌋₊
        rw [hdiv]
        refine ⟨hcpos, ?_⟩
        · apply Nat.le_floor
          have h1 : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hk'.1.2) (Nat.floor_le hx)
          rw [le_div_iff₀ (by positivity)]
          have : (k : ℝ) = (2 * q : ℕ) * c := by rw [hc]; push_cast; ring
          push_cast at this
          nlinarith
      · intro a ha b hb hab
        have h1 := hmap a ha
        have h2 := hmap b hb
        simp only at hab
        calc a = 2 * q * (a / (2 * q)) := (Nat.mul_div_cancel' h1).symm
          _ = 2 * q * (b / (2 * q)) := by rw [hab]
          _ = b := Nat.mul_div_cancel' h2
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k)).card : ℝ)
        ≤ (⌊x / (2 * q)⌋₊ : ℝ) := by exact_mod_cast hcard
      _ ≤ x / (2 * q) := Nat.floor_le (by positivity)

end P246zSieve

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_sieve (x z : ℝ) (t j J : ℕ) (hx : 8 ≤ x) (hz : 1 ≤ z) (hj : 1 ≤ j) (hjJ : 4 * j ≤ J ^ 2)
    (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (hW : 0 < ∑ B ∈ 𝔅, w B) (R : ℝ)
    (hR : R * ∑ B ∈ 𝔅, w B ^ 2 ≤ (∑ B ∈ 𝔅, w B) ^ 2) (𝒬 : Finset ℕ)
    (h𝒬 : ∀ q ∈ 𝒬, Odd q ∧ z < q ∧ (q : ℝ) ≤ x ∧ ArithmeticFunction.cardFactors q ≤ t ∧
      ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ (1 / (J : ℝ) ^ 2) * ∑ B ∈ 𝔅, w B)
    (hM4 : (M : ℝ) ^ 4 ≤ (z / 2) ^ j)
    (hM2 : 32 * ((j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < (M : ℝ) ^ 2)
    (hRj : 16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < R) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ ∃ q ∈ 𝒬, q ∣ k)).card : ℝ) ≤ x / Real.log x ^ 2 := by
  by_contra hcon
  push Not at hcon
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 < L := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h8 : Real.log 8 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ ∃ q ∈ 𝒬, q ∣ k) with hS
  -- every q is positive
  have hqpos : ∀ q ∈ 𝒬, 0 < q := by
    intro q hq
    have := (h𝒬 q hq).2.1
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  -- Step A
  have hA : (S.card : ℝ) ≤ ∑ q ∈ 𝒬, x / (2 * q) := by
    have hsub : S ⊆ 𝒬.biUnion (fun q => (Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k)) := by
      intro k hk
      rw [hS, mem_filter] at hk
      obtain ⟨hk1, hk2, q, hq, hqk⟩ := hk
      rw [mem_biUnion]
      exact ⟨q, hq, mem_filter.mpr ⟨hk1, hk2, hqk⟩⟩
    calc (S.card : ℝ) ≤ ((𝒬.biUnion (fun q => (Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ q ∈ 𝒬, (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ q ∣ k)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ q ∈ 𝒬, x / (2 * q) := sum_le_sum (fun q hq => P246zSieve.count_mult x hx0.le q (h𝒬 q hq).1)
  -- Step B
  have hB : 2 / L ^ 2 < ∑ q ∈ 𝒬, (1 : ℝ) / q := by
    have h1 : x / L ^ 2 < ∑ q ∈ 𝒬, x / (2 * q) := lt_of_lt_of_le hcon hA
    have e : ∑ q ∈ 𝒬, x / (2 * (q : ℝ)) = (x / 2) * ∑ q ∈ 𝒬, (1 : ℝ) / q := by
      rw [mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have : (q : ℝ) ≠ 0 := by exact_mod_cast (hqpos q hq).ne'
      field_simp
    rw [e] at h1
    have h2 : (x / 2) * (2 / L ^ 2) < (x / 2) * ∑ q ∈ 𝒬, (1 : ℝ) / q := by
      have : (x / 2) * (2 / L ^ 2) = x / L ^ 2 := by field_simp
      rw [this]; exact h1
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  -- Step C: dyadic ranges
  set R₀ := Nat.log 2 ⌊x⌋₊ + 1 with hR₀
  have hR0 : (R₀ : ℝ) ≤ 2 * L := by
    have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h1 : (2 : ℕ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ)) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
      have : (((2 : ℕ) ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      push_cast at this
      exact this.trans (Nat.floor_le hx0.le)
    have h3 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2
    have h4 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ L / 0.6931471803 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊x⌋₊)]
    rw [hR₀]; push_cast
    have : L / 0.6931471803 + 1 ≤ 2 * L := by
      rw [div_add_one (by norm_num), div_le_iff₀ (by norm_num)]
      nlinarith
    linarith
  have hmaps : ∀ q ∈ 𝒬, Nat.log 2 q ∈ Finset.range R₀ := by
    intro q hq
    rw [Finset.mem_range, hR₀]
    have hqle : q ≤ ⌊x⌋₊ := Nat.le_floor (h𝒬 q hq).2.2.1
    have := Nat.log_mono_right (b := 2) hqle
    omega
  have hpig : ∃ i : ℕ, (2 : ℝ) ^ i / L ^ 3 ≤ ((𝒬.filter (fun q => Nat.log 2 q = i)).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hfib : ∀ i ∈ Finset.range R₀, ∑ q ∈ 𝒬.filter (fun q => Nat.log 2 q = i), (1 : ℝ) / q ≤ 1 / L ^ 3 := by
      intro i _
      have h2i : (0 : ℝ) < 2 ^ i := by positivity
      calc ∑ q ∈ 𝒬.filter (fun q => Nat.log 2 q = i), (1 : ℝ) / q
          ≤ ∑ q ∈ 𝒬.filter (fun q => Nat.log 2 q = i), (1 : ℝ) / 2 ^ i := by
            apply sum_le_sum
            intro q hq
            rw [mem_filter] at hq
            have hle : (2 : ℕ) ^ i ≤ q := by
              rw [← hq.2]; exact Nat.pow_log_le_self 2 (hqpos q hq.1).ne'
            have : (2 : ℝ) ^ i ≤ q := by exact_mod_cast hle
            exact one_div_le_one_div_of_le h2i this
        _ = ((𝒬.filter (fun q => Nat.log 2 q = i)).card : ℝ) * (1 / 2 ^ i) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ i / L ^ 3) * (1 / 2 ^ i) := by
            apply mul_le_mul_of_nonneg_right (hno i).le (by positivity)
        _ = 1 / L ^ 3 := by field_simp
    have hsum := Finset.sum_fiberwise_of_maps_to (s := 𝒬) (t := Finset.range R₀) (g := fun q => Nat.log 2 q) hmaps (fun q => (1 : ℝ) / q)
    have : ∑ q ∈ 𝒬, (1 : ℝ) / q ≤ (R₀ : ℝ) * (1 / L ^ 3) := by
      rw [← hsum]
      calc ∑ i ∈ Finset.range R₀, ∑ q ∈ 𝒬.filter (fun q => Nat.log 2 q = i), (1 : ℝ) / q
          ≤ ∑ i ∈ Finset.range R₀, 1 / L ^ 3 := sum_le_sum hfib
        _ = (R₀ : ℝ) * (1 / L ^ 3) := by rw [sum_const, card_range, nsmul_eq_mul]
    have h5 : (R₀ : ℝ) * (1 / L ^ 3) ≤ 2 / L ^ 2 := by
      have : (R₀ : ℝ) * (1 / L ^ 3) ≤ (2 * L) * (1 / L ^ 3) :=
        mul_le_mul_of_nonneg_right hR0 (by positivity)
      calc (R₀ : ℝ) * (1 / L ^ 3) ≤ (2 * L) * (1 / L ^ 3) := this
        _ = 2 / L ^ 2 := by field_simp
    linarith
  obtain ⟨i, hi⟩ := hpig
  set 𝒬i := 𝒬.filter (fun q => Nat.log 2 q = i) with h𝒬i
  set X : ℝ := (2 : ℝ) ^ i with hX
  set n : ℝ := (𝒬i.card : ℝ) with hn
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hnX : X / L ^ 3 ≤ n := hi
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hnX
  have hne : 𝒬i.Nonempty := by
    rw [← Finset.card_pos]
    have h0 : (0 : ℝ) < (𝒬i.card : ℝ) := hnpos
    exact_mod_cast h0
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀' := mem_filter.mp hq₀
  have hq₀lt : (q₀ : ℝ) < 2 * X := by
    have : q₀ < 2 ^ (i + 1) := by
      rw [← hq₀'.2]; exact Nat.lt_pow_succ_log_self (by norm_num) q₀
    have : (q₀ : ℝ) < ((2 : ℝ)) ^ (i + 1) := by exact_mod_cast this
    rw [pow_succ] at this; linarith
  have hzX : z / 2 < X := by
    have := (h𝒬 q₀ hq₀'.1).2.1
    linarith
  have hXM : (M : ℝ) ^ 4 ≤ X ^ j := hM4.trans (pow_le_pow_left₀ (by linarith) hzX.le j)
  -- the constants
  set P : ℝ := ((j * t + 1 : ℕ) : ℝ) ^ t with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 (j * t))
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hM1 : (1 : ℝ) ≤ M := by
    have h0 : (0 : ℝ) < (M : ℝ) ^ 2 := lt_of_le_of_lt (by positivity) hM2
    have : M ≠ 0 := by
      intro h; rw [h] at h0; simp at h0
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  -- n ≥ j
  have hnj : (j : ℝ) ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : X < j * L ^ 3 := by
      have := lt_of_le_of_lt hnX hlt
      rwa [div_lt_iff₀ (by positivity)] at this
    have h2 : X ^ j < ((j : ℝ) * L ^ 3) ^ j := pow_lt_pow_left₀ h1 (by linarith) (by omega)
    have h3 : ((j : ℝ) * L ^ 3) ^ j ≤ ((j : ℝ) * L ^ 3 * P) ^ j :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hP1) j
    have h4 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by nlinarith [sq_nonneg ((M : ℝ) ^ 2 - 1), sq_nonneg (M : ℝ)]
    have h5 : 0 ≤ ((j : ℝ) * L ^ 3 * P) ^ j := by positivity
    linarith
  -- amplification
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h] at hjJ; omega
    · exact h
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hamp := LarsenShiftedCarmichael.p246z_quad_amplify 𝔅 h𝔅 M hM w hw hW 𝒬i (2 ^ (i + 1)) t j
    (fun q hq => by
      have hq' := mem_filter.mp hq
      refine ⟨(h𝒬 q hq'.1).1, ?_, (h𝒬 q hq'.1).2.2.2.1⟩
      have : q < 2 ^ (i + 1) := by
        rw [← hq'.2]; exact Nat.lt_pow_succ_log_self (by norm_num) q
      exact this.le)
    (1 / (J : ℝ) ^ 2)
    (by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have : (4 * j : ℝ) ≤ (J : ℝ) ^ 2 := by exact_mod_cast hjJ
      linarith)
    (fun q hq => (h𝒬 q (mem_filter.mp hq).1).2.2.2.2)
  have hlow := P246zSieve.choose_lower 𝒬i.card j (by
    have h0 : (j : ℝ) ≤ (𝒬i.card : ℝ) := hnj
    exact_mod_cast h0)
  have hRpos : 0 < R := lt_trans (by positivity) hRj
  have hVW : (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 ≤ 1 / R := by
    rw [div_le_div_iff₀ (by positivity) hRpos]
    linarith
  have hY : (((2 ^ (i + 1) : ℕ)) : ℝ) = 2 * X := by push_cast; rw [pow_succ]; ring
  rw [hY] at hamp
  have hpow : ((j * t + 1 : ℕ) : ℝ) ^ (t * j) = P ^ j := by rw [hP, ← pow_mul]
  rw [hpow] at hamp
  refine P246zSieve.contra X L M R P n j hj hX1 hLpos hP1 hM1 hXM hM2 hRj hnX ?_
  have hjp : (0 : ℝ) ≤ (j : ℝ) ^ j := by positivity
  calc n ^ j ≤ (j : ℝ) ^ j * (𝒬i.card.choose j : ℝ) := hlow
    _ ≤ (j : ℝ) ^ j * (P ^ j * (4 * ((2 * X) ^ j + 1) * (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 + 16 * (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hamp hjp
    _ ≤ (j : ℝ) ^ j * (P ^ j * (4 * ((2 * X) ^ j + 1) / R + 16 * (M : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hjp
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 4 * ((2 * X) ^ j + 1) * (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 =
            4 * ((2 * X) ^ j + 1) * ((∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2) := by ring
        rw [this]
        have h4 : 4 * ((2 * X) ^ j + 1) * ((∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2) ≤ 4 * ((2 * X) ^ j + 1) * (1 / R) :=
          mul_le_mul_of_nonneg_left hVW (by positivity)
        have h5 : 4 * ((2 * X) ^ j + 1) * (1 / R) = 4 * ((2 * X) ^ j + 1) / R := by ring
        linarith
    _ = (j : ℝ) ^ j * P ^ j * (4 * ((2 * X) ^ j + 1) / R + 16 * (M : ℝ) ^ 2) := by ring
