/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_field_count`, Prove2Me theorem 8e8ef222-ecf8-5e5c-be33-073b58788a5b
  https://prove2.me/theorems/8e8ef222-ecf8-5e5c-be33-073b58788a5b
Submission bff444cb-a702-4086-83b7-7fb75307bc79 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_field_count`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_field_count {k : Type} [Field k] [Finite k] (d : ℕ) :
    Nat.card {z : k // z ≠ 0 ∧ z ^ d = 1} = Nat.gcd (Nat.card k - 1) d := by
  have h1 : Nat.card {z : k // z ≠ 0 ∧ z ^ d = 1} = Nat.card (powMonoidHom d : kˣ →* kˣ).ker := by
    apply Nat.card_congr
    refine ⟨fun z => ⟨Units.mk0 z.1 z.2.1, ?_⟩, fun u => ⟨(u.1 : k), u.1.ne_zero, ?_⟩, ?_, ?_⟩
    · rw [MonoidHom.mem_ker]; ext; simpa using z.2.2
    · have := u.2; rw [MonoidHom.mem_ker] at this
      have := congrArg (fun x : kˣ => (x : k)) this
      simpa using this
    · intro z; rfl
    · intro u; ext; rfl
  have h2 : Nat.card kˣ = Nat.card k - 1 := by
    have := Fintype.ofFinite k
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [h1, IsCyclic.card_powMonoidHom_ker, h2]
