/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_two_dual`, Prove2Me theorem 30929e3b-634d-56fe-8fa6-e45172169195
  https://prove2.me/theorems/30929e3b-634d-56fe-8fa6-e45172169195
Submission 4cbd3bb0-0941-42fa-bff3-9faadd228ec7 by vincentmele,
  submitted 2026-12-30 03:07 UTC, accepted 2026-12-30 03:08 UTC.
Statement by vincentmele, published 2026-12-30 03:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_dual`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
A proper subgroup `K = ⟨S⟩` of a finite abelian 2-group `H` lies in the kernel of a non-trivial homomorphism
`H → {±1}`. Let `Q = H/K ≠ 1`, a finite abelian 2-group. Characters of a finite abelian group into `ℂˣ` separate points
(`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`), so there is `φ : Q → ℂˣ` with `φ ā ≠ 1`. As `Q` has
exponent `2^N`, there is a least `e` with `φ^(2^e) = 1`, and `e ≥ 1`; then `f = φ^(2^(e-1))` is non-trivial with
`f² = 1`, so takes values in `{±1}`, and composing with `H → Q` gives the character.
-/

open Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_dual {H : Type} [CommGroup H] [Finite H] (h2 : ∀ h : H, ∃ n : ℕ, h ^ (2 ^ n) = 1)
    (S : Set H) (hS : Subgroup.closure S ≠ ⊤) :
    ∃ ξ : H →* ℤˣ, ξ ≠ 1 ∧ ∀ s ∈ S, ξ s = 1 := by
  classical
  set K := Subgroup.closure S with hK
  haveI : K.Normal := Subgroup.normal_of_comm K
  haveI : Fintype H := Fintype.ofFinite H
  haveI : Fintype (H ⧸ K) := Fintype.ofFinite _
  -- an element outside K
  obtain ⟨a, ha⟩ : ∃ a : H, a ∉ K := by
    by_contra hcon
    push Not at hcon
    exact hS ((Subgroup.eq_top_iff' K).mpr hcon)
  have ha1 : ((a : H ⧸ K)) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]; exact ha
  -- a character of the quotient not trivial at a
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (H ⧸ K) ℂ ha1
  -- uniform exponent
  have hex : ∀ x : H ⧸ K, ∃ n : ℕ, x ^ (2 ^ n) = 1 := by
    intro x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn⟩ := h2 h
    exact ⟨n, by rw [← QuotientGroup.mk_pow, hn]; rfl⟩
  choose nx hnx using hex
  set N := Finset.univ.sup nx with hN
  have hNex : ∀ x : H ⧸ K, x ^ (2 ^ N) = 1 := by
    intro x
    have hle : nx x ≤ N := Finset.le_sup (f := nx) (Finset.mem_univ x)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, pow_mul, hnx x, one_pow]
  have hP : ∃ e : ℕ, ∀ x : H ⧸ K, (φ x) ^ (2 ^ e) = 1 := ⟨N, fun x => by rw [← map_pow, hNex x, map_one]⟩
  set e := Nat.find hP with he
  have hPe : ∀ x : H ⧸ K, (φ x) ^ (2 ^ e) = 1 := Nat.find_spec hP
  have he0 : e ≠ 0 := by
    intro h0
    have := hPe ((a : H ⧸ K))
    rw [h0] at this
    simp at this
    exact hφ this
  have hmin : ¬ ∀ x : H ⧸ K, (φ x) ^ (2 ^ (e - 1)) = 1 := Nat.find_min hP (by omega)
  push Not at hmin
  obtain ⟨x₀, hx₀⟩ := hmin
  -- f x = (φ x)^(2^(e-1)) is ±1
  have hsq : ∀ x : H ⧸ K, ((φ x) ^ (2 ^ (e - 1)) : ℂˣ) = 1 ∨ ((φ x) ^ (2 ^ (e - 1)) : ℂˣ) = -1 := by
    intro x
    have h1 : ((φ x) ^ (2 ^ (e - 1))) * ((φ x) ^ (2 ^ (e - 1))) = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ']
      have : e - 1 + 1 = e := by omega
      rw [this]; exact hPe x
    have h2' : (((φ x) ^ (2 ^ (e - 1)) : ℂˣ) : ℂ) * (((φ x) ^ (2 ^ (e - 1)) : ℂˣ) : ℂ) = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) h1
      simpa [Units.val_mul] using this
    rcases mul_self_eq_one_iff.mp h2' with h | h
    · left; exact Units.ext h
    · right; exact Units.ext (by simpa using h)
  have hne : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : ℂˣ => (u : ℂ)) h
    simp at this
    have h3 : (2 : ℂ) = 0 := by linear_combination -this
    norm_num at h3
  -- the sign character on the quotient
  let sgn : (H ⧸ K) →* ℤˣ :=
    { toFun := fun x => if ((φ x) ^ (2 ^ (e - 1)) : ℂˣ) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro x y
        have hmul : (φ (x * y)) ^ (2 ^ (e - 1)) = (φ x) ^ (2 ^ (e - 1)) * (φ y) ^ (2 ^ (e - 1)) := by
          rw [map_mul, mul_pow]
        simp only [hmul]
        rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;> rw [hx, hy] <;> simp [hne] }
  have hsgn : ∀ x, (sgn x = 1 ↔ ((φ x) ^ (2 ^ (e - 1)) : ℂˣ) = 1) := by
    intro x
    show (if ((φ x) ^ (2 ^ (e - 1)) : ℂˣ) = 1 then (1 : ℤˣ) else -1) = 1 ↔ _
    split_ifs with h
    · simp [h]
    · simp [h]
  refine ⟨sgn.comp (QuotientGroup.mk' K), ?_, ?_⟩
  · intro hξ
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective x₀
    have := congrArg (fun ξ : H →* ℤˣ => ξ h₀) hξ
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.one_apply] at this
    exact hx₀ ((hsgn _).mp this)
  · intro s hs
    have : (s : H ⧸ K) = 1 := (QuotientGroup.eq_one_iff s).mpr (Subgroup.subset_closure hs)
    simp [this]
