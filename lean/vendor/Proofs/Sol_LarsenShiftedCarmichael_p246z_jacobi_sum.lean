/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_jacobi_sum`, Prove2Me theorem ce1eb4f0-98fc-50c4-acb5-dd6f97fa3bba
  https://prove2.me/theorems/ce1eb4f0-98fc-50c4-acb5-dd6f97fa3bba
Submission 6880de1c-ce8c-43df-a617-929da5376b46 by vincentmele,
  submitted 2026-12-30 02:19 UTC, accepted 2026-12-30 02:20 UTC.
Statement by vincentmele, published 2026-12-30 02:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_jacobi_sum`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
for distinct odd squarefree `B, B'`, `|∑_{n ≤ N, n odd} J(BB' | n)| ≤ 4BB'`.

Put `D = BB'` and `g(n) = J(D | n)` for odd `n`, `0` for even `n`. Then `g` has period `4D` (`jacobiSym.mod_right'`).
A prime `ℓ` divides exactly one of `B, B'`, so `D = ℓ D₁` with `ℓ ∤ D₁`. Take a non-residue `c` modulo `ℓ` and, by the
Chinese remainder theorem, `q₀ ≡ c (ℓ)`, `q₀ ≡ 1 (4 D₁)`; quadratic reciprocity (`q₀ ≡ 1 (4)`) gives
`J(D | q₀) = J(q₀ | D) = J(c | ℓ) J(1 | D₁) = -1`. Multiplication by `q₀` permutes the residues modulo `4D` and
`g(q₀ n) = -g(n)`, so `g` sums to `0` over a period; a partial period contributes at most `4D` in absolute value.
-/

open LarsenShiftedCarmichael Finset

namespace P246zJac

private noncomputable def g (D : ℕ) (n : ℕ) : ℝ := if Odd n then (jacobiSym (D : ℤ) n : ℝ) else 0

private lemma g_abs_le (D n : ℕ) : |g D n| ≤ 1 := by
  unfold g
  split_ifs
  · rcases jacobiSym.trichotomy (D : ℤ) n with h | h | h <;> rw [h] <;> norm_num
  · simp

private lemma g_mod (D : ℕ) (hD : 0 < D) (n : ℕ) : g D (n % (4 * D)) = g D n := by
  unfold g
  have hpar : Odd (n % (4 * D)) ↔ Odd n := by
    have h4 : Even (4 * D) := Even.mul_right (by decide) D
    constructor
    · intro h
      rw [← Nat.mod_add_div n (4 * D)]
      exact h.add_even (h4.mul_right _)
    · intro h; exact h.mod_even h4
  by_cases hn : Odd n
  · rw [if_pos (hpar.mpr hn), if_pos hn, jacobiSym.mod_right' D hn]
  · rw [if_neg (fun h => hn (hpar.mp h)), if_neg hn]

private lemma g_add (D : ℕ) (hD : 0 < D) (n m : ℕ) : g D (m * (4 * D) + n) = g D n := by
  rw [← g_mod D hD (m * (4 * D) + n), ← g_mod D hD n]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]

/-- A residue `q₀` with `J(D | q₀) = -1`, coprime to `4D`. -/
private lemma exists_q₀ (B B' : ℕ) (hB : Odd B) (hB' : Odd B') (hsB : Squarefree B) (hsB' : Squarefree B')
    (hne : B ≠ B') :
    ∃ q₀ : ℕ, Odd q₀ ∧ Nat.Coprime q₀ (4 * (B * B')) ∧ jacobiSym ((B * B' : ℕ) : ℤ) q₀ = -1 := by
  -- a prime dividing exactly one of B, B'
  have hB0 : B ≠ 0 := by rintro rfl; exact absurd hB (by decide)
  have hB'0 : B' ≠ 0 := by rintro rfl; exact absurd hB' (by decide)
  have key : ∀ X Y : ℕ, Odd X → Odd Y → Squarefree X → Squarefree Y → (∃ ℓ, ℓ.Prime ∧ ℓ ∣ X ∧ ¬ ℓ ∣ Y) →
      ∃ q₀ : ℕ, Odd q₀ ∧ Nat.Coprime q₀ (4 * (X * Y)) ∧ jacobiSym ((X * Y : ℕ) : ℤ) q₀ = -1 := by
    intro X Y hX hY hsX hsY ⟨ℓ, hℓ, hℓX, hℓY⟩
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hX0 : X ≠ 0 := by rintro rfl; exact absurd hX (by decide)
    have hY0 : Y ≠ 0 := by rintro rfl; exact absurd hY (by decide)
    obtain ⟨X₁, rfl⟩ := hℓX
    set D₁ := X₁ * Y with hD₁
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hX) (even_iff_two_dvd.mpr (dvd_mul_right 2 X₁))
    have hℓX₁ : ¬ ℓ ∣ X₁ := by
      intro h
      obtain ⟨t, rfl⟩ := h
      have := hsX ℓ ⟨t, by ring⟩
      exact hℓ.one_lt.ne' (Nat.isUnit_iff.mp this)
    have hℓD₁ : ¬ ℓ ∣ D₁ := by
      rw [hD₁]; intro h
      rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · exact hℓX₁ h
      · exact hℓY h
    -- a non-residue modulo ℓ
    have hchar : ringChar (ZMod ℓ) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hℓ2
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    -- CRT
    have hcop : Nat.Coprime ℓ (4 * D₁) := by
      apply Nat.Coprime.mul_right
      · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes hℓ Nat.prime_two).mpr hℓ2
      · exact (Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓD₁
    set q := Nat.chineseRemainder hcop a.val 1 with hq
    have hq1 : (q : ℕ) ≡ a.val [MOD ℓ] := (Nat.chineseRemainder hcop a.val 1).2.1
    have hq2 : (q : ℕ) ≡ 1 [MOD 4 * D₁] := (Nat.chineseRemainder hcop a.val 1).2.2
    have hq4 : (q : ℕ) % 4 = 1 := by
      have := Nat.ModEq.of_mul_right D₁ hq2
      unfold Nat.ModEq at this; omega
    have hqodd : Odd (q : ℕ) := by
      rw [Nat.odd_iff]; omega
    have hD₁odd : Odd D₁ := by
      rw [hD₁]
      exact (Nat.odd_mul.mp hX).2.mul hY
    have hXYodd : Odd (ℓ * X₁ * Y) := hX.mul hY
    refine ⟨q, hqodd, ?_, ?_⟩
    · -- coprime to 4 (ℓ X₁ Y) = ℓ * (4 * D₁)
      have e : 4 * (ℓ * X₁ * Y) = ℓ * (4 * D₁) := by rw [hD₁]; ring
      rw [e]
      apply Nat.Coprime.mul_right
      · -- q ≡ a.val (ℓ), a ≠ 0
        have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
        intro hdiv
        have : (a.val : ZMod ℓ) = 0 := by
          have h1 : ((q : ℕ) : ZMod ℓ) = (a.val : ZMod ℓ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hq1
          rw [← h1]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
        rw [ZMod.natCast_zmod_val] at this
        exact ha0 this
      · have := Nat.ModEq.gcd_eq hq2
        rw [Nat.Coprime, this, Nat.gcd_one_left]
    · -- J(ℓ X₁ Y | q) = J(q | ℓ X₁ Y) = J(q | ℓ) J(q | D₁) = -1
      have hrec := jacobiSym.quadratic_reciprocity_one_mod_four hq4 hXYodd
      rw [← hrec]
      have e2 : ℓ * X₁ * Y = ℓ * D₁ := by rw [hD₁]; ring
      rw [e2]
      haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      haveI : NeZero D₁ := ⟨hD₁odd.pos.ne'⟩
      rw [jacobiSym.mul_right]
      have h1 : jacobiSym (q : ℤ) D₁ = 1 := by
        have hm : (q : ℕ) % D₁ = 1 % D₁ := Nat.ModEq.of_mul_left 4 hq2
        have e : ((q : ℕ) : ℤ) % (D₁ : ℤ) = (1 : ℤ) % (D₁ : ℤ) := by
          rw [← Int.natCast_mod, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, ← Int.natCast_mod, hm]
        rw [jacobiSym.mod_left' e, jacobiSym.one_left]
      have h2 : jacobiSym (q : ℤ) ℓ = -1 := by
        have hm : (q : ℕ) % ℓ = a.val % ℓ := hq1
        have e : ((q : ℕ) : ℤ) % (ℓ : ℤ) = ((a.val : ℕ) : ℤ) % (ℓ : ℤ) := by
          rw [← Int.natCast_mod, ← Int.natCast_mod, hm]
        rw [jacobiSym.mod_left' e]
        apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        exact ha
      rw [h1, h2]; norm_num
  -- the symmetric difference of the prime factors is non-empty
  by_cases h : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ B ∧ ¬ ℓ ∣ B'
  · exact key B B' hB hB' hsB hsB' h
  · have h' : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ B' ∧ ¬ ℓ ∣ B := by
      by_contra h''
      push Not at h h''
      apply hne
      have hpf : B.primeFactors = B'.primeFactors := by
        ext ℓ
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hd, _⟩; exact ⟨hp, h ℓ hp hd, hB'0⟩
        · rintro ⟨hp, hd, _⟩; exact ⟨hp, h'' ℓ hp hd, hB0⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsB, ← Nat.prod_primeFactors_of_squarefree hsB', hpf]
    obtain ⟨q₀, h1, h2, h3⟩ := key B' B hB' hB hsB' hsB h'
    refine ⟨q₀, h1, by rw [mul_comm B B']; exact h2, by rw [mul_comm B B']; exact h3⟩

end P246zJac

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_jacobi_sum (B B' : ℕ) (hB : Odd B) (hB' : Odd B') (hsB : Squarefree B) (hsB' : Squarefree B')
    (hne : B ≠ B') (N : ℕ) :
    |∑ n ∈ (Finset.range (N + 1)).filter Odd, (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ)| ≤ 4 * B * B' := by
  set D := B * B' with hD
  have hDpos : 0 < D := (hB.mul hB').pos
  have hP4pos : 0 < 4 * D := by omega
  -- rewrite as a sum of g
  have hsum : ∑ n ∈ (Finset.range (N + 1)).filter Odd, (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ) =
      ∑ n ∈ Finset.range (N + 1), P246zJac.g D n := by
    rw [Finset.sum_filter]; rfl
  rw [hsum]
  -- zero sum over a period
  obtain ⟨q₀, hq₀odd, hq₀cop, hq₀J⟩ := P246zJac.exists_q₀ B B' hB hB' hsB hsB' hne
  have hq₀J' : jacobiSym (D : ℤ) q₀ = -1 := hq₀J
  have hq₀cop' : Nat.Coprime q₀ (4 * D) := hq₀cop
  have hgq : ∀ n, P246zJac.g D (q₀ * n) = - P246zJac.g D n := by
    intro n
    unfold P246zJac.g
    by_cases hn : Odd n
    · rw [if_pos (hq₀odd.mul hn), if_pos hn]
      have : NeZero q₀ := ⟨hq₀odd.pos.ne'⟩
      have : NeZero n := ⟨hn.pos.ne'⟩
      rw [jacobiSym.mul_right, hq₀J']; push_cast; ring
    · have : ¬ Odd (q₀ * n) := by
        intro h; exact hn (Nat.odd_mul.mp h).2
      rw [if_neg this, if_neg hn, neg_zero]
  have hperiod : ∑ n ∈ Finset.range (4 * D), P246zJac.g D n = 0 := by
    set φ : ℕ → ℕ := fun n => (q₀ * n) % (4 * D) with hφ
    have hinj : Set.InjOn φ (Finset.range (4 * D) : Set ℕ) := by
      intro n hn n' hn' h
      simp only [coe_range, Set.mem_Iio] at hn hn'
      simp only [hφ] at h
      have h1 : q₀ * n ≡ q₀ * n' [MOD (4 * D)] := h
      have h2 := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hq₀cop') h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at h2
      exact h2
    have himg : (Finset.range (4 * D)).image φ = Finset.range (4 * D) := by
      apply eq_of_subset_of_card_le
      · intro m hm
        rw [mem_image] at hm
        obtain ⟨n, _, rfl⟩ := hm
        exact mem_range.mpr (Nat.mod_lt _ hP4pos)
      · rw [card_image_of_injOn hinj]
    have h1 : ∑ n ∈ Finset.range (4 * D), P246zJac.g D n = ∑ n ∈ Finset.range (4 * D), P246zJac.g D (φ n) := by
      conv_lhs => rw [← himg]
      exact sum_image hinj
    have h2 : ∑ n ∈ Finset.range (4 * D), P246zJac.g D (φ n) = - ∑ n ∈ Finset.range (4 * D), P246zJac.g D n := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro n _
      simp only [hφ]
      rw [P246zJac.g_mod D hDpos, hgq]
    linarith
  -- full blocks vanish
  have hblocks : ∀ m : ℕ, ∑ n ∈ Finset.range (m * (4 * D)), P246zJac.g D n = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      rw [← hperiod]
      apply sum_congr rfl
      intro n _
      exact P246zJac.g_add D hDpos n m
  -- split N + 1 = q (4 * D) + r
  have hsplit : N + 1 = (N + 1) / (4 * D) * (4 * D) + (N + 1) % (4 * D) :=
    (Nat.div_add_mod' (N + 1) (4 * D)).symm
  rw [hsplit, sum_range_add, hblocks, zero_add]
  have hpart : ∑ x ∈ Finset.range ((N + 1) % (4 * D)), P246zJac.g D ((N + 1) / (4 * D) * (4 * D) + x) =
      ∑ x ∈ Finset.range ((N + 1) % (4 * D)), P246zJac.g D x := by
    apply sum_congr rfl; intro x _; exact P246zJac.g_add D hDpos x _
  rw [hpart]
  calc |∑ x ∈ Finset.range ((N + 1) % (4 * D)), P246zJac.g D x|
      ≤ ∑ x ∈ Finset.range ((N + 1) % (4 * D)), |P246zJac.g D x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.range ((N + 1) % (4 * D)), (1 : ℝ) := sum_le_sum (fun x _ => P246zJac.g_abs_le D x)
    _ = ((N + 1) % (4 * D) : ℕ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ ((4 * D : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_lt _ hP4pos).le
    _ = 4 * B * B' := by rw [hD]; push_cast; ring
