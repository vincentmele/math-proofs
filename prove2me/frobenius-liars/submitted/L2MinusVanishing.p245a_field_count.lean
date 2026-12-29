import Mathlib
import Definitions.Def_L2MinusVanishing

theorem solution {k : Type} [Field k] [Finite k] (d : ℕ) :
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
