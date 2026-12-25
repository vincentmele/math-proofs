import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- Conclusion of piece D, for every modulus. -/
private def InducedStatement : Prop :=
  ∀ (Q : ℕ) [NeZero Q],
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1)

private theorem t12_sigma_val (s s' : Σ f : ℕ, DirichletCharacter ℂ f) (h : s = s') (n : ℕ) :
    s.2 (n : ZMod s.1) = s'.2 (n : ZMod s'.1) := by
  subst h; rfl

private theorem t12_val_coprime (Q : ℕ) [NeZero Q] (ϑ : DirichletCharacter ℂ Q) (n : ℕ) (hn : n.Coprime Q) :
    ϑ (n : ZMod Q) = ϑ.primitiveCharacter (n : ZMod ϑ.conductor) := by
  have h := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
    (a := (n : ℤ)) (by simpa using (Nat.isCoprime_iff_coprime.mpr hn))
  simpa using h.symm

private theorem t12_induced_primitive : InducedStatement := by
  intro Q _
  refine ⟨fun ϑ => ⟨ϑ.conductor, ϑ.primitiveCharacter⟩, ?_, ?_⟩
  · intro ϑ ϑ' h
    ext a
    have hcop : Nat.Coprime (ZMod.val (a : ZMod Q)) Q := ZMod.val_coe_unit_coprime a
    have ha' : ((ZMod.val (a : ZMod Q) : ℕ) : ZMod Q) = (a : ZMod Q) := ZMod.natCast_zmod_val _
    rw [← ha', t12_val_coprime Q ϑ _ hcop, t12_val_coprime Q ϑ' _ hcop]
    exact t12_sigma_val _ _ h _
  · intro ϑ
    refine ⟨Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero ϑ),
      DirichletCharacter.conductor_dvd_level ϑ, DirichletCharacter.primitiveCharacter_isPrimitive ϑ,
      fun h => ?_, fun n hn => t12_val_coprime Q ϑ n hn⟩
    exact fun h1 => h (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)

private theorem solution_local : ∀ (Q : ℕ) [NeZero Q],
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1) :=
  t12_induced_primitive


theorem _root_.P2MRelease.sol_CarmichaelShort_t12_induced_primitive (Q : ℕ) [NeZero Q] :
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1) :=
  t12_induced_primitive Q
