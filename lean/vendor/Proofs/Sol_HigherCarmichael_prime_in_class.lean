/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.prime_in_class`, Prove2Me theorem 997727e7-b8d4-5aff-bbe7-39ece3768761
  https://prove2.me/theorems/997727e7-b8d4-5aff-bbe7-39ece3768761
Submission 58518292-c2b2-44ed-aa5c-fed2a577ffee by vincentmele,
  submitted 2026-12-24 16:46 UTC, accepted 2026-12-24 16:47 UTC.
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_prime_in_class`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_NearCubicPrimality_uniform_character_theta_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

private lemma p210p_block_split (f : ℕ → ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ r ∈ Finset.Icc 0 ⌊x⌋₊, f r =
      ∑ r ∈ Finset.Icc 0 ⌊x/2⌋₊, f r +
        ∑ r ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)), f r := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 ⌊x⌋₊) (fun r : ℕ => (r:ℝ) ≤ x/2)]
  have hfl : ⌊x/2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by linarith)
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, (Nat.le_floor_iff (by linarith)).2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by omega⟩, (Nat.le_floor_iff (by linarith)).1 h2⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, not_le]

private lemma p210p_class_sum (L : ℕ) [NeZero L] (g : ℕ) (hg : Nat.Coprime g L) (x E : ℝ)
    (hE : ∀ χ : DirichletCharacter ℂ L,
      ‖(∑ r ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)),
          if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) -
        (if χ = 1 then ((x/2 : ℝ) : ℂ) else 0)‖ ≤ 2 * E) :
    x/2 - (L.totient : ℝ) * (2 * E) ≤ (L.totient : ℝ) *
      (∑ r ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)),
        if Nat.Prime r ∧ (g : ZMod L) = (r : ZMod L) then Real.log r else 0) := by
  classical
  set F0 := (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)) with hF0
  have hunit : IsUnit (g : ZMod L) := (ZMod.isUnit_iff_coprime g L).2 hg
  set a : ZMod L := (g : ZMod L) with ha
  set T : DirichletCharacter ℂ L → ℂ := fun χ => ∑ r ∈ F0,
    (if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) with hT
  set Q : ℝ := ∑ r ∈ F0, (if Nat.Prime r ∧ a = (r : ZMod L) then Real.log r else 0) with hQ
  have key : ∑ χ : DirichletCharacter ℂ L, χ a⁻¹ * T χ = (L.totient : ℂ) * (Q : ℂ) := by
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm, hQ, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hp : Nat.Prime r
    · have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (r : ZMod L)
      have e : ∑ χ : DirichletCharacter ℂ L, χ a⁻¹ * (((Real.log r : ℝ) : ℂ) * χ (r : ZMod L)) =
          ((Real.log r : ℝ) : ℂ) * ∑ χ : DirichletCharacter ℂ L, χ a⁻¹ * χ (r : ZMod L) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      simp only [hp, if_true, true_and]
      rw [e, h]
      split_ifs <;> simp [mul_comm]
    · simp [hp]
  have hsum : (L.totient : ℂ) * (Q : ℂ) - ((x/2 : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ L,
        χ a⁻¹ * (T χ - if χ = 1 then ((x/2 : ℝ) : ℂ) else 0) := by
    rw [← key]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    have hinv : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a
      ((ZMod.inv_mul_eq_one_of_isUnit hunit a).2 rfl)
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ L)]
    · rw [MulChar.one_apply hinv]; simp
    · intro χ _ hχ
      simp [hχ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hcard : (Fintype.card (DirichletCharacter ℂ L) : ℝ) = (L.totient : ℝ) := by
    have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  have hnorm : ‖(L.totient : ℂ) * (Q : ℂ) - ((x/2 : ℝ) : ℂ)‖ ≤ (L.totient : ℝ) * (2 * E) := by
    rw [hsum]
    calc _ ≤ ∑ χ : DirichletCharacter ℂ L,
          ‖χ a⁻¹ * (T χ - if χ = 1 then ((x/2 : ℝ) : ℂ) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ L, (2 * E) := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul]
          calc _ ≤ 1 * ‖T χ - if χ = 1 then ((x/2 : ℝ) : ℂ) else 0‖ := by
                apply mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _)
                exact norm_nonneg _
            _ ≤ 2 * E := by rw [one_mul]; exact hE χ
      _ = (L.totient : ℝ) * (2 * E) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h2 : ((L.totient : ℝ) * Q - x/2 : ℝ) = ((L.totient : ℂ) * (Q : ℂ) - ((x/2 : ℝ) : ℂ)).re := by
    simp
  have h3 : ((L.totient : ℝ) * Q - x/2) ≥ -((L.totient : ℝ) * (2 * E)) := by
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hnorm)).1
    rw [← h2] at this
    linarith
  linarith


private lemma p210p_pick (F : Finset ℕ) (x : ℝ) (hx : 2 ≤ x) (hF : ∀ r ∈ F, (r:ℝ) ≤ x)
    (h : Real.log x < ∑ r ∈ F, Real.log r) : ∃ r ∈ F, (r:ℝ) < x := by
  by_contra hcon
  push Not at hcon
  have hsub : F ⊆ {⌊x⌋₊} := by
    intro r hr
    have h1 : (r:ℝ) = x := le_antisymm (hF r hr) (hcon r hr)
    have : ⌊x⌋₊ = r := by rw [← h1, Nat.floor_natCast]
    simp [this]
  have h2 : ∑ r ∈ F, Real.log r ≤ ∑ r ∈ ({⌊x⌋₊} : Finset ℕ), Real.log r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => Real.log_natCast_nonneg r)
  rw [Finset.sum_singleton] at h2
  have h3 : 0 < (⌊x⌋₊ : ℝ) := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast this
  have h4 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log h3 (Nat.floor_le (by linarith))
  linarith

private theorem p210p_main (hGRH : ABCarmichael.GRHStatement) :
    ∃ Z₀ : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ g : ℕ, Nat.Coprime g L → ∀ Z : ℝ, Z₀ ≤ Z →
      ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ≡ g [MOD L] ∧
        ((L : ℝ) * Z) ^ 6 / 2 < (p₀ : ℝ) ∧ (p₀ : ℝ) < ((L : ℝ) * Z) ^ 6 := by
  obtain ⟨C, hC, hθ⟩ := NearCubicPrimality.uniform_character_theta_count
    (fun q _ χ s h1 h2 => hGRH q χ s h1 h2)
  refine ⟨168 * C + 13, ?_⟩
  intro L hL g hg Z hZ
  have : NeZero L := ⟨by omega⟩
  have hZ13 : 13 ≤ Z := by linarith
  have hL2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  set t : ℝ := (L:ℝ) * Z with ht
  have ht26 : 26 ≤ t := by rw [ht]; nlinarith
  set x : ℝ := t ^ 6 with hxdef
  have hxt : t ≤ x := le_self_pow₀ (by linarith) (by norm_num)
  have hx4 : 4 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hsx : Real.sqrt x = t ^ 3 := by
    rw [hxdef, show t ^ 6 = (t ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set E : ℝ := C * Real.sqrt x * Real.log x * Real.log ((L:ℝ) * x) with hEdef
  have hL1 : (1:ℝ) ≤ L := by linarith
  -- the bound for each character on the block
  have hE : ∀ χ : DirichletCharacter ℂ L,
      ‖(∑ r ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)),
          if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) -
        (if χ = 1 then ((x/2 : ℝ) : ℂ) else 0)‖ ≤ 2 * E := by
    intro χ
    have e1 := hθ L χ x (by linarith)
    have e2 := hθ L χ (x/2) (by linarith)
    have hs := p210p_block_split
      (fun r => if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) x hx0
    have hsq : Real.sqrt (x/2) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    have hl1 : Real.log (x/2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have hl2 : Real.log ((L:ℝ) * (x/2)) ≤ Real.log ((L:ℝ) * x) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl0 : 0 ≤ Real.log (x/2) := Real.log_nonneg (by linarith)
    have hl3 : 0 ≤ Real.log ((L:ℝ) * (x/2)) := Real.log_nonneg (by nlinarith)
    have hs0 := Real.sqrt_nonneg (x/2)
    have hE2 : C * Real.sqrt (x/2) * Real.log (x/2) * Real.log ((L:ℝ) * (x/2)) ≤ E := by
      rw [hEdef]
      have hs1 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hlx : 0 ≤ Real.log x := by linarith
      apply mul_le_mul _ hl2 hl3 (by positivity)
      apply mul_le_mul _ hl1 hl0 (by positivity)
      exact mul_le_mul_of_nonneg_left hsq hC.le
    have hdec : (∑ r ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)),
          if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) -
        (if χ = 1 then ((x/2 : ℝ) : ℂ) else 0) =
        ((∑ r ∈ Finset.Icc 0 ⌊x⌋₊, if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) -
          (if χ = 1 then (x:ℂ) else 0)) -
        ((∑ r ∈ Finset.Icc 0 ⌊x/2⌋₊, if Nat.Prime r then ((Real.log r : ℝ) : ℂ) * χ (r : ZMod L) else 0) -
          (if χ = 1 then ((x/2 : ℝ):ℂ) else 0)) := by
      rw [hs]
      split_ifs
      · push_cast; ring
      · ring
    rw [hdec]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hcls := p210p_class_sum L g hg x E hE
  -- numerical estimate
  have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < t by linarith)]
  have hlx : Real.log x = 6 * Real.log t := by rw [hxdef, Real.log_pow]; norm_num
  have hlLt : Real.log (L:ℝ) ≤ Real.log t :=
    Real.log_le_log (by linarith) (by rw [ht]; nlinarith)
  have hlLx : Real.log ((L:ℝ) * x) ≤ 7 * Real.log t := by
    rw [Real.log_mul (by linarith) (by linarith), hlx]; linarith
  have hlLx0 : 0 ≤ Real.log ((L:ℝ) * x) := Real.log_nonneg (by nlinarith)
  have hE_le : E ≤ C * t ^ 3 * (6 * Real.log t) * (7 * Real.log t) := by
    rw [hEdef, hsx, hlx]
    apply mul_le_mul_of_nonneg_left hlLx
    positivity
  have hE_le2 : E ≤ 42 * C * t ^ 5 := by
    have : Real.log t * Real.log t ≤ t * t := mul_le_mul hlt hlt hl (by linarith)
    calc E ≤ _ := hE_le
      _ = 42 * C * t ^ 3 * (Real.log t * Real.log t) := by ring
      _ ≤ 42 * C * t ^ 3 * (t * t) := by
          apply mul_le_mul_of_nonneg_left this; positivity
      _ = 42 * C * t ^ 5 := by ring
  have ht5 : t ≤ t ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hE0 : 0 ≤ E := by
    rw [hEdef]; have := Real.sqrt_nonneg x; have : 0 ≤ Real.log x := by linarith
    positivity
  have hphiL : (L.totient : ℝ) ≤ L := by exact_mod_cast Nat.totient_le L
  have hphi1 : (1 : ℝ) ≤ L.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hlogx : Real.log x ≤ 6 * t ^ 5 := by rw [hlx]; linarith
  -- main inequality: Q > log x
  have hbig : (L.totient : ℝ) * (2 * E + Real.log x) < x / 2 := by
    have h1 : 2 * E + Real.log x ≤ (84 * C + 6) * t ^ 5 := by nlinarith
    have h2 : (L.totient : ℝ) * (2 * E + Real.log x) ≤ L * ((84 * C + 6) * t ^ 5) :=
      mul_le_mul hphiL h1 (by linarith) (by linarith)
    have h3 : (L:ℝ) * ((84 * C + 6) * t ^ 5) < x / 2 := by
      have : x = L * Z * t ^ 5 := by rw [hxdef]; rw [show t ^ 6 = t * t ^ 5 by ring, ht]
      rw [this]
      have ht5p : 0 < t ^ 5 := by positivity
      have : (84 * C + 6) < Z / 2 := by linarith
      calc (L:ℝ) * ((84 * C + 6) * t ^ 5) = L * t ^ 5 * (84 * C + 6) := by ring
        _ < L * t ^ 5 * (Z / 2) := by
            apply mul_lt_mul_of_pos_left this; positivity
        _ = L * Z * t ^ 5 / 2 := by ring
    linarith
  set F0 := (Finset.Icc 0 ⌊x⌋₊).filter (fun r : ℕ => x/2 < (r:ℝ)) with hF0
  set F1 := F0.filter (fun r : ℕ => Nat.Prime r ∧ (g : ZMod L) = (r : ZMod L)) with hF1
  have hQ : ∑ r ∈ F0, (if Nat.Prime r ∧ (g : ZMod L) = (r : ZMod L) then Real.log r else 0) =
      ∑ r ∈ F1, Real.log r := by
    exact (Finset.sum_filter _ _).symm
  rw [hQ] at hcls
  have hQgt : Real.log x < ∑ r ∈ F1, Real.log r := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (by linarith : (0:ℝ) ≤ L.totient)
    linarith
  have hF1x : ∀ r ∈ F1, (r:ℝ) ≤ x := by
    intro r hr
    rw [hF1, hF0] at hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    exact (Nat.le_floor_iff hx0).1 hr.1.1.2
  obtain ⟨r, hr, hrx⟩ := p210p_pick F1 x (by linarith) hF1x hQgt
  rw [hF1, hF0] at hr
  simp only [Finset.mem_filter, Finset.mem_Icc] at hr
  obtain ⟨⟨⟨_, _⟩, hlow⟩, hprime, hres⟩ := hr
  exact ⟨r, hprime, ((ZMod.natCast_eq_natCast_iff r g L).1 hres.symm), hlow, hrx⟩

end HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_prime_in_class (hGRH : ABCarmichael.GRHStatement) :
    ∃ Z₀ : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ g : ℕ, Nat.Coprime g L → ∀ Z : ℝ, Z₀ ≤ Z →
      ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ≡ g [MOD L] ∧
        ((L : ℝ) * Z) ^ 6 / 2 < (p₀ : ℝ) ∧ (p₀ : ℝ) < ((L : ℝ) * Z) ^ 6 :=
  HigherCarmichael.p210p_main hGRH
