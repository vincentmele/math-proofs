/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245f_n2_cover`, Prove2Me theorem 4f061b92-fa92-51bf-9fea-d7ec60b870f2
  https://prove2.me/theorems/4f061b92-fa92-51bf-9fea-d7ec60b870f2
Submission 28d5856b-4bf2-4491-9d08-e16c1495c6c0 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245f_n2_cover`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245FCover

/-- Integers `n ≤ N` with `p ∣ n`, `ℓ ∣ n + 1`, for coprime `p`, `ℓ`: at most `N / (p ℓ) + 1`. -/
private lemma cnt_two (p ℓ N : ℕ) (hcop : Nat.Coprime p ℓ) (hp : 0 < p) (hℓ : 0 < ℓ) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => p ∣ n ∧ ℓ ∣ n + 1)).card ≤ N / (p * ℓ) + 1 := by
  have hpl : 0 < p * ℓ := Nat.mul_pos hp hℓ
  have h := Finset.card_le_card_of_injOn (fun n : ℕ => n / (p * ℓ))
    (s := (Finset.Icc 1 N).filter (fun n : ℕ => p ∣ n ∧ ℓ ∣ n + 1))
    (t := Finset.range (N / (p * ℓ) + 1)) ?_ ?_
  · simpa using h
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := p * ℓ) hn.1.2
    omega
  · intro n hn n' hn' hnn
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn hn'
    simp only at hnn
    have h1 : n ≡ n' [MOD p] := by
      have a : n ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hn.2.1
      have b : n' ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hn'.2.1
      exact a.trans b.symm
    have h2 : n ≡ n' [MOD ℓ] := by
      have a : n + 1 ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).2 hn.2.2
      have b : n' + 1 ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).2 hn'.2.2
      exact Nat.ModEq.add_right_cancel' 1 (a.trans b.symm)
    have h3 : n ≡ n' [MOD p * ℓ] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
    have h4 : n % (p * ℓ) = n' % (p * ℓ) := h3
    have e1 := Nat.div_add_mod n (p * ℓ)
    have e2 := Nat.div_add_mod n' (p * ℓ)
    rw [hnn, h4] at e1
    omega

private lemma mod_cases (p ℓ : ℕ) (hp : 2 ≤ p) (hℓ : ℓ.Prime) (h : ℓ ∣ p ^ 2 - 1) :
    (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) ∧ ℓ ≤ p + 1 ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) := by
  have hℓ2 := hℓ.two_le
  have e : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    zify [show 1 ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]; ring
  rw [e] at h
  have hd : ℓ ∣ p - 1 ∨ ℓ ∣ p + 1 := by
    rcases (Nat.Prime.dvd_mul hℓ).1 h with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  refine ⟨hd, ?_, ?_⟩
  · rcases hd with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact Nat.le_of_dvd (by omega) h1
  · rcases hd with h1 | h1
    · left
      have hc : 1 ≡ p [MOD ℓ] := (Nat.modEq_iff_dvd' (by omega)).2 h1
      have : p % ℓ = 1 % ℓ := hc.symm
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    · right
      have e1 := Nat.mod_add_div p ℓ
      have h2 : ℓ ∣ p % ℓ + 1 := by
        have : p + 1 = (p % ℓ + 1) + ℓ * (p / ℓ) := by omega
        rw [this] at h1
        exact (Nat.dvd_add_left (dvd_mul_right ℓ _)).1 h1
      have h3 := Nat.le_of_dvd (by omega) h2
      have h4 : p % ℓ < ℓ := Nat.mod_lt _ (by omega)
      omega

open Classical in
private theorem main (x : ℝ) (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card : ℝ) ≤
    x * ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  set M := ⌊Tpar x⌋₊ with hM
  set N := ⌊x⌋₊ with hN
  set Lx := (Finset.Icc 1 (M + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ) with hLx
  set Pl : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Icc 1 M).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)) with hPl
  set Cn : ℕ → ℕ → Finset ℕ := fun ℓ p => (Finset.Icc 1 N).filter (fun n : ℕ => p ∣ n ∧ ℓ ∣ n + 1) with hCn
  have hcover : (Finset.Icc 1 N).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1) ⊆ Lx.biUnion (fun ℓ => (Pl ℓ).biUnion (fun p => Cn ℓ p)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨hn1, p, ℓ, hpQ, hℓ, hBℓ, hpn, hℓn, hℓp⟩ := hn
    obtain ⟨hpp, hBp, hpT, hp4, hpℓ⟩ := hpQ
    have hp2 := hpp.two_le
    obtain ⟨-, hle, hmod⟩ := mod_cases p ℓ hp2 hℓ hℓp
    have hpM : p ≤ M := Nat.le_floor hpT
    simp only [Finset.mem_biUnion]
    refine ⟨ℓ, ?_, p, ?_, ?_⟩
    · simp only [hLx, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hℓ.one_lt.le, by omega⟩, hℓ, hBℓ⟩
    · simp only [hPl, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hpM⟩, hpp, hmod⟩
    · simp only [hCn, Finset.mem_filter]
      exact ⟨hn1, hpn, hℓn⟩
  have hcard : ((Finset.Icc 1 N).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card ≤ ∑ ℓ ∈ Lx, ∑ p ∈ Pl ℓ, (Cn ℓ p).card := by
    refine le_trans (Finset.card_le_card hcover) (le_trans Finset.card_biUnion_le ?_)
    apply Finset.sum_le_sum
    intro ℓ _
    exact Finset.card_biUnion_le
  have hterm : ∀ ℓ ∈ Lx, ∀ p ∈ Pl ℓ, ((Cn ℓ p).card : ℝ) ≤ x / ((p : ℝ) * ℓ) + 1 := by
    intro ℓ hℓ p hp
    simp only [hLx, Finset.mem_filter, Finset.mem_Icc] at hℓ
    simp only [hPl, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hℓ1, hℓM⟩, hℓp, hBℓ⟩ := hℓ
    obtain ⟨⟨hp1, hpM⟩, hpp, hpmod⟩ := hp
    have hℓ2 := hℓp.two_le
    have hne : p ≠ ℓ := by
      intro h; subst h
      rw [Nat.mod_self] at hpmod
      omega
    have hcop : Nat.Coprime p ℓ := (Nat.coprime_primes hpp hℓp).2 hne
    have h1 := cnt_two p ℓ N hcop hpp.pos hℓp.pos
    have h2 : (((N / (p * ℓ) : ℕ)) : ℝ) ≤ (N : ℝ) / ((p : ℝ) * ℓ) := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := p * ℓ)
      simpa using this
    have h3 : (N : ℝ) ≤ x := Nat.floor_le hx0
    have h4 : (N : ℝ) / ((p : ℝ) * ℓ) ≤ x / ((p : ℝ) * ℓ) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : ((Cn ℓ p).card : ℝ) ≤ ((N / (p * ℓ) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h5
    linarith
  have hreal : (((Finset.Icc 1 N).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card : ℝ) ≤ ∑ ℓ ∈ Lx, ∑ p ∈ Pl ℓ, (x / ((p : ℝ) * ℓ) + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    refine le_trans h ?_
    push_cast
    apply Finset.sum_le_sum
    intro ℓ hℓ
    apply Finset.sum_le_sum
    intro p hp
    exact hterm ℓ hℓ p hp
  refine le_trans hreal (le_of_eq ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  field_simp

end P245FCover

open P245FCover in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245f_n2_cover (x : ℝ) (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card : ℝ) ≤
    x * ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) :=
  main x hx
