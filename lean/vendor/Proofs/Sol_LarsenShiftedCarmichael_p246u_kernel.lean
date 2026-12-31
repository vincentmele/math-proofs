/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_kernel`, Prove2Me theorem 235f1f2b-efc7-5fdf-bcfb-5d0104dd4557
  https://prove2.me/theorems/235f1f2b-efc7-5fdf-bcfb-5d0104dd4557
Submission b27638cb-2a54-49a7-b2e1-5431ab0c506e by vincentmele,
  submitted 2026-12-30 02:14 UTC, accepted 2026-12-30 02:15 UTC.
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_kernel`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The kernel of a non-trivial character of odd order

For a Dirichlet character `χ ≠ 1` modulo `N` of odd order, `H = ker(χ on (ℤ/N)ˣ)` is a proper subgroup whose index
`|χ((ℤ/N)ˣ)|` is odd (every value is an `ord(χ)`-th root of unity, so the image has no element of order `2`), and
`χ(z) = 1` exactly when `z` is a unit in `H` (`χ` vanishes on non-units).
-/

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_kernel (N : ℕ) (hN : 0 < N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hodd : Odd (orderOf χ)) :
    ∃ H : Subgroup (ZMod N)ˣ, H ≠ ⊤ ∧ Odd H.index ∧
      ∀ z : ZMod N, χ z = 1 ↔ ∃ u ∈ H, (u : ZMod N) = z := by
  haveI : NeZero N := ⟨hN.ne'⟩
  refine ⟨(MulChar.toUnitHom χ).ker, ?_, ?_, ?_⟩
  · intro htop
    apply hχ
    apply MulChar.ext
    intro u
    have hu : u ∈ (MulChar.toUnitHom χ).ker := htop ▸ Subgroup.mem_top u
    rw [MonoidHom.mem_ker] at hu
    have := congrArg (fun v : ℂˣ => (v : ℂ)) hu
    simp only [MulChar.coe_toUnitHom, Units.val_one] at this
    rw [this, MulChar.one_apply_coe]
  · rw [Subgroup.index_ker]
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ Nat.card (MulChar.toUnitHom χ).range := by omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' 2 h2
    obtain ⟨u, hu⟩ := ζ.2
    have hpow : (ζ : ℂˣ) ^ orderOf χ = 1 := by
      rw [← hu]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, ← MulChar.pow_apply_coe, pow_orderOf_eq_one,
        MulChar.one_apply_coe, Units.val_one]
    have hord : orderOf (ζ : ℂˣ) = 2 := (Subgroup.orderOf_coe ζ).trans hζ
    have hdvd : 2 ∣ orderOf χ := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)
  · intro z
    by_cases hz : IsUnit z
    · obtain ⟨u, rfl⟩ := hz
      constructor
      · intro h1
        refine ⟨u, ?_, rfl⟩
        rw [MonoidHom.mem_ker]
        apply Units.ext
        rw [MulChar.coe_toUnitHom, Units.val_one, h1]
      · rintro ⟨v, hv, hvu⟩
        rw [MonoidHom.mem_ker] at hv
        have := congrArg (fun w : ℂˣ => (w : ℂ)) hv
        simp only [MulChar.coe_toUnitHom, Units.val_one] at this
        rw [← hvu, this]
    · constructor
      · intro h1
        rw [MulChar.map_nonunit χ hz] at h1
        exact absurd h1 zero_ne_one
      · rintro ⟨v, _, hvu⟩
        exact absurd (hvu ▸ v.isUnit) hz
