/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.prescribed_factor`, Prove2Me theorem baf4dd2f-6cd5-565a-b227-a07ff4c7155d
  https://prove2.me/theorems/baf4dd2f-6cd5-565a-b227-a07ff4c7155d
Submission 4bca692e-81dc-4427-8faf-559549f4b538 by vincentmele,
  submitted 2026-12-25 01:14 UTC, accepted 2026-12-25 01:15 UTC.
Statement by vincentmele, published 2026-12-25 00:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_prescribed_factor`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_counting_proposition_exact
import Theorems.Thm_ABCarmichael_supply_corollary
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212f_beta0_pos : 0 < beta0 := by unfold beta0; positivity

private lemma p212f_beta0_lt : beta0 < 1 / 2 := by
  unfold beta0
  have : Real.exp (-(1 / 5 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- The number `m₀ * n'` is an `(a, b)`-Carmichael number prime to `b`, when `n'` is as in the counting
proposition with `c = 1`, `u = b`, `v = m₀`, `M₀` the product of the `|ℓ - a|`, `ℓ ∣ m₀`. -/
private lemma p212f_pf_elt (a b : ℤ) (hb : b ≠ 0) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsqm : Squarefree m₀)
    (hcopb : Nat.Coprime m₀ b.natAbs) (M₀ : ℕ) (hM : ∀ ℓ ∈ m₀.primeFactors, ((ℓ : ℤ) - a).natAbs ∣ M₀)
    (n' : ℕ) (hsq : Squarefree n') (hcard : 2 ≤ n'.primeFactors.card)
    (hall : ∀ p ∈ n'.primeFactors, (((b * (m₀ : ℤ)).natAbs : ℕ) : ℝ) < p ∧
      ((Nat.lcm M₀ (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ (m₀ : ℤ) * n' - b) :
    IsABCarmichael a b (m₀ * n') ∧ Nat.Coprime (m₀ * n') b.natAbs ∧ Nat.Coprime m₀ n' := by
  have hne : n'.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hpn' : p ≤ n' := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
  have hBp : (b * (m₀ : ℤ)).natAbs < p := by exact_mod_cast (hall p hp).1
  have h2 := hpp.two_le
  have hbm : (b * (m₀ : ℤ)).natAbs = b.natAbs * m₀ := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hbB : b.natAbs ≤ (b * (m₀ : ℤ)).natAbs := by rw [hbm]; exact Nat.le_mul_of_pos_right _ hm₀
  have hmB : m₀ ≤ (b * (m₀ : ℤ)).natAbs := by rw [hbm]; exact Nat.le_mul_of_pos_left _ hb1
  have hcop : Nat.Coprime m₀ n' := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓm hℓn
    have hℓmem : ℓ ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
    have hBl : (b * (m₀ : ℤ)).natAbs < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
    have := Nat.le_of_dvd hm₀ hℓm
    omega
  have hmn0 : m₀ * n' ≠ 0 := Nat.mul_ne_zero (by omega) hn0
  have hn'n : n' ≤ m₀ * n' := Nat.le_mul_of_pos_left n' hm₀
  have hsub : n'.primeFactors ⊆ (m₀ * n').primeFactors := Nat.primeFactors_mono (dvd_mul_left n' m₀) hmn0
  refine ⟨⟨by omega, ?_, Nat.squarefree_mul_iff.mpr ⟨hcop, hsqm, hsq⟩, ?_, ?_⟩, ?_, hcop⟩
  · intro hpr
    have := Finset.card_le_card hsub
    rw [hpr.primeFactors] at this
    simp at this
    omega
  · intro h
    have : b.natAbs = m₀ * n' := by subst h; exact Int.natAbs_natCast _
    omega
  · intro r hr
    have hrd : r ∣ m₀ * n' := Nat.dvd_of_mem_primeFactors hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hmain := (hall p hp).2
    have hM₀ : (M₀ : ℤ) ∣ (m₀ : ℤ) * n' - b :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans hmain
    push_cast
    rcases (Nat.Prime.dvd_mul hrp).mp hrd with hrm | hrn
    · have hrmem : r ∈ m₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrm, by omega⟩
      have h1 : ((r : ℤ) - a) ∣ (M₀ : ℤ) :=
        Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hM r hrmem))
      exact h1.trans hM₀
    · have hrmem : r ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
      have h := (hall r hrmem).2
      have h' := (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right M₀
          (((1 : ℕ) : ℤ) * r - a).natAbs)).trans h
      have h'' := Int.natAbs_dvd.mp h'
      simpa using h''
  · apply Nat.Coprime.mul hcopb
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓn hℓb
    have hℓmem : ℓ ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
    have hBl : (b * (m₀ : ℤ)).natAbs < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
    have := Nat.le_of_dvd hb1 hℓb
    omega

private theorem p212f_prescribed_factor_main :
    GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
    ∀ m₀ : ℕ, 1 ≤ m₀ → Squarefree m₀ → Odd m₀ → Nat.Coprime m₀ b.natAbs →
      (∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
    ∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
          ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
            n.primeFactors.card = m₀.primeFactors.card + R ∧
            (n : ℝ) ≤ (m₀ : ℝ) * (R : ℝ) ^ ((R : ℝ) / α)}.ncard : ℝ) := by
  intro hGRH a b ha hb hab m₀ hm₀ hsq hodd hcopb hg α hα0 hα1 ε hε
  have hb0 := p212f_beta0_pos
  have hm0 : (m₀ : ℤ) ≠ 0 := by exact_mod_cast (by omega : m₀ ≠ 0)
  have hbm0 : b * (m₀ : ℤ) ≠ 0 := mul_ne_zero hb hm0
  set M₀ : ℕ := ∏ ℓ ∈ m₀.primeFactors, ((ℓ : ℤ) - a).natAbs with hM₀def
  have hMcop : Nat.Coprime M₀ (b * (m₀ : ℤ)).natAbs :=
    by rw [hM₀def]; exact Nat.Coprime.prod_left (fun ℓ hℓ => hg ℓ hℓ)
  have hMpos : 1 ≤ M₀ := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [hM₀def]
    apply Finset.prod_ne_zero_iff.mpr
    intro ℓ hℓ h0
    have h0' : (ℓ : ℤ) - a = 0 := Int.natAbs_eq_zero.mp h0
    have := hg ℓ hℓ
    rw [h0', Int.gcd_zero_left] at this
    have hbm : (b * (m₀ : ℤ)).natAbs = b.natAbs * m₀ := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [hbm] at this
    have hm1 : m₀ = 1 := Nat.eq_one_of_mul_eq_one_left this
    have hℓm := (Nat.mem_primeFactors.mp hℓ)
    rw [hm1] at hℓm
    exact hℓm.1.one_lt.ne' (Nat.dvd_one.mp hℓm.2.1)
  have hMdvd : ∀ ℓ ∈ m₀.primeFactors, ((ℓ : ℤ) - a).natAbs ∣ M₀ :=
    fun ℓ hℓ => Finset.dvd_prod_of_mem _ hℓ
  have hEO : Even a ∨ Odd (b * (m₀ : ℤ)).natAbs := by
    rcases hab with h | h
    · exact Or.inl h
    · right
      rw [Int.natAbs_odd]
      exact h.mul (by exact_mod_cast hodd)
  have hS : Supply 1 a (b * (m₀ : ℤ)).natAbs α :=
    (supply_corollary α hα0 (by linarith)).1 a _ ha (Int.natAbs_pos.mpr hbm0) hEO
  have hB1 : 1 ≤ (b * (m₀ : ℤ)).natAbs := Int.natAbs_pos.mpr hbm0
  obtain ⟨R₀, hR₀⟩ := counting_proposition_exact hGRH 1 le_rfl a b (m₀ : ℤ) ha hb hm0 M₀ hMpos hMcop
    (b * (m₀ : ℤ)).natAbs hB1 α (by linarith) hα1 hS ε hε
  refine ⟨max R₀ 2, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  refine (hR₀ R (le_trans (le_max_left _ _) hR)).trans ?_
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hfinT : ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
            n.primeFactors.card = m₀.primeFactors.card + R ∧
            (n : ℝ) ≤ (m₀ : ℝ) * (R : ℝ) ^ ((R : ℝ) / α)} : Set ℕ).Finite := by
    refine (Set.finite_Iic ⌈(m₀ : ℝ) * (R : ℝ) ^ ((R : ℝ) / α)⌉₊).subset ?_
    rintro n ⟨_, _, _, _, hn⟩
    exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil _))
  refine Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn (fun n' => m₀ * n') ?_
    (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hm₀ hxy) hfinT)
  intro n' hn'
  obtain ⟨hsq', hle, hcd, hall⟩ := hn'
  obtain ⟨h1, h2, h3⟩ := p212f_pf_elt a b hb m₀ hm₀ hsq hcopb M₀ hMdvd n' hsq' (by omega)
    (fun p hp => ⟨(hall p hp).1, (hall p hp).2.2⟩)
  refine ⟨h1, h2, dvd_mul_right _ _, ?_, ?_⟩
  · have hn'0 : n' ≠ 0 := by
      rintro rfl
      exact not_squarefree_zero hsq'
    rw [Nat.primeFactors_mul (by omega) hn'0,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h3), hcd]
  · push_cast
    exact mul_le_mul_of_nonneg_left hle hm'.le

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_prescribed_factor :
    ABCarmichael.GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
    ∀ m₀ : ℕ, 1 ≤ m₀ → Squarefree m₀ → Odd m₀ → Nat.Coprime m₀ b.natAbs →
      (∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
    ∀ α : ℝ, ABCarmichael.beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
          ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
            n.primeFactors.card = m₀.primeFactors.card + R ∧
            (n : ℝ) ≤ (m₀ : ℝ) * (R : ℝ) ^ ((R : ℝ) / α)}.ncard : ℝ) :=
  ABCarmichaelOmega.p212f_prescribed_factor_main
