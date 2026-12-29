/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.rational_korselt`, Prove2Me theorem 4e171d62-dec4-5c92-92c2-a3e84cabf1c1
  https://prove2.me/theorems/4e171d62-dec4-5c92-92c2-a3e84cabf1c1
Submission 971ee1ea-307a-4e6f-8751-cf8fffadd9e0 by vincentmele,
  submitted 2026-12-23 06:26 UTC, accepted 2026-12-23 08:05 UTC.
Statement by vincentmele, published 2026-12-22 20:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_rational_korselt`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_counting_proposition
import Theorems.Thm_ABCarmichael_supply_corollary
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_one_le (T : ℝ) (e f : ℝ) (hef : e ≤ f) (hT : 1 ≤ T) : T ^ e ≤ T ^ f :=
  Real.rpow_le_rpow_of_exponent_le hT hef

private lemma p186_lich_lt : lichtmanExp < 3 / 10 := by
  have hs : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  unfold lichtmanExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma p186_lich_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

private lemma p186_beta0_pos : 0 < beta0 := by unfold beta0; positivity

private lemma p186_beta0_lt : beta0 < 1 / 2 := by
  unfold beta0
  have : Real.exp (-(1 / 5 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

private lemma p186_sub_rk (α : ℚ) (hnum : α.num ≠ 0) (hden : 2 ≤ α.den) (T : ℝ) :
    ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ T ∧ 2 ≤ N.primeFactors.card ∧
        ∀ p ∈ N.primeFactors, (((α.num * (α.den : ℤ)).natAbs : ℕ) : ℝ) < p ∧
          Int.gcd (((α.den : ℕ) : ℤ) * p - α.num) (α.num * (α.den : ℤ)) = 1 ∧
          ((Nat.lcm 1 (((α.den : ℕ) : ℤ) * p - α.num).natAbs : ℕ) : ℤ) ∣
            (α.den : ℤ) * N - α.num}.ncard) ≤
    ({N : ℕ | Squarefree N ∧ ¬ N.Prime ∧ IsKorseltNumber α N ∧
        Nat.Coprime N (α.num * α.den).natAbs ∧ (N : ℝ) ≤ T}.ncard) := by
  have hm : (α.num * (α.den : ℤ)) ≠ 0 := mul_ne_zero hnum (by exact_mod_cast (by omega : α.den ≠ 0))
  apply Set.ncard_le_ncard
  · rintro n ⟨hsq, hT, hcard, hall⟩
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hpn' : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
    have h2 := hpp.two_le
    refine ⟨hsq, ?_, ⟨by omega, ?_, ?_⟩, ?_, hT⟩
    · intro hpr
      rw [hpr.primeFactors] at hcard
      simp at hcard
    · intro h
      have : α.den = 1 := by subst h; simp
      omega
    · intro q hq
      have h := (hall q hq).2.2
      rw [Nat.lcm_one_left] at h
      have h' := Int.natAbs_dvd.mp h
      simpa using h'
    · apply Nat.coprime_of_dvd
      intro ℓ hℓ hℓn hℓm
      have hℓmem : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
      have hBl : (α.num * (α.den : ℤ)).natAbs < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hℓm
      exact (not_le.mpr hBl) this
  · refine (Set.finite_Iic ⌈T⌉₊).subset ?_
    rintro n ⟨_, _, _, _, hn⟩
    exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil T))

private theorem p186_rational_korselt_main (hGRH : GRHStatement) (α : ℚ) (hnum : α.num ≠ 0)
    (hden : 2 ≤ α.den) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
      ({N : ℕ | Squarefree N ∧ ¬ N.Prime ∧ IsKorseltNumber α N ∧
        Nat.Coprime N (α.num * α.den).natAbs ∧ (N : ℝ) ≤ T}.ncard : ℝ) := by
  have hb0 := p186_beta0_pos
  have hb1 := p186_beta0_lt
  have hc : 1 ≤ α.den := by omega
  have hden0 : (α.den : ℤ) ≠ 0 := by exact_mod_cast (by omega : α.den ≠ 0)
  have hm : (α.num * (α.den : ℤ)) ≠ 0 := mul_ne_zero hnum hden0
  have hcop : IsCoprime ((α.den : ℕ) : ℤ) α.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd ((α.den : ℤ).natAbs) α.num.natAbs = 1
    rw [Int.natAbs_natCast]
    exact α.reduced.symm
  set δ := min (ε / 2) ((1 / 2 - beta0) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ (1 / 2 - beta0) / 2 := min_le_right _ _
  have hS := (supply_corollary (beta0 + δ) (by linarith) (by linarith)).2 α.den α.num hc hnum hcop
  have hB1 : 1 ≤ (α.num * (α.den : ℤ)).natAbs := Int.natAbs_pos.mpr hm
  have hprop := counting_proposition hGRH α.den hc α.num α.num (α.den : ℤ) hnum hnum hden0 1 le_rfl
    (Nat.coprime_one_left _) (((α.num * (α.den : ℤ)).natAbs : ℕ) : ℝ) (by exact_mod_cast hB1)
    (beta0 + δ) (by linarith) (by linarith) hS (ε / 2) (by linarith)
  filter_upwards [hprop, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hexp : 1 - beta0 - ε ≤ 1 - (beta0 + δ) - ε / 2 := by linarith
  exact (p186_one_le T _ _ hexp hT1).trans (hT.trans (Nat.cast_le.mpr (p186_sub_rk α hnum hden T)))

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_rational_korselt (hGRH : ABCarmichael.GRHStatement) (α : ℚ) (hnum : α.num ≠ 0) (hden : 2 ≤ α.den)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ABCarmichael.beta0 - ε) ≤
      ({N : ℕ | Squarefree N ∧ ¬ N.Prime ∧ ABCarmichael.IsKorseltNumber α N ∧
        Nat.Coprime N (α.num * α.den).natAbs ∧ (N : ℝ) ≤ T}.ncard : ℝ) :=
  ABCarmichael.p186_rational_korselt_main hGRH α hnum hden ε hε
