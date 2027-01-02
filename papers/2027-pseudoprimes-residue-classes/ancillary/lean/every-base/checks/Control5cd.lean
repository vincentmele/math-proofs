import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import Head_residues_with_character

/-!
# Stage 5c-5d: controls (positive and must-fail) for `residues_with_character`
-/

namespace Control5cd

open PomeranceWagstaff PomeranceWagstaffBases

/-- Positive control: `a = 5`, `q = 20`, `α = 1` (R1 is void as `3 ∤ 20`, and (R2) holds): the forward conclusion with `k = 2` follows from the
headline, so the hypotheses of the headline are satisfiable, and the units `19, 19` (`19 ≡ 3 (mod 4)`, `19 ≡ 4 (mod 5)`, `J(5 | 19) = 1`) are the witness. -/
theorem control_res_pos : ∃ u : Fin (if (1 : ℕ) ≡ 1 [MOD 4] then 2 else 3) → ℕ,
    (∀ i, IsAdmissible 20 (u i) ∧ jacobiSym ((5 : ℕ) : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ 1 [MOD 20] :=
  (residues_with_character 5 20 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)).1
    ⟨fun h => absurd h (by norm_num), fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Must fail: without (R2) the forward part is false.  For `a = 5`, `q = 20`, `α = 11` (`J(5 | 11) = 1`, `3 ∤ 20`, so (R1) is void, but `11 ≡ 1 (mod 5)` and
`11 ≢ 1 (mod 4)`) there are no three admissible units with `J(5 | u) = 1` and product `≡ 11 (mod 20)`: every such unit is `≡ 19 (mod 20)` (checked case by
case modulo 20, independently of `PW5.adm_mod5`), so the product is `≡ 19`. -/
theorem control_R2_needed : ¬ ∃ u : Fin 3 → ℕ,
    (∀ i, IsAdmissible 20 (u i) ∧ jacobiSym ((5 : ℕ) : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ 11 [MOD 20] := by
  rintro ⟨u, hu, hp⟩
  have key : ∀ n : ℕ, IsAdmissible 20 n → jacobiSym ((5 : ℕ) : ℤ) n = 1 → n % 20 = 19 := by
    intro n hn hJ
    obtain ⟨hc, h4, hl⟩ := hn
    have hodd : Odd n := by rw [Nat.odd_iff]; omega
    have hm := jacobiSym.mod_right' 5 hodd
    have h5 : n % 5 ≠ 0 := by
      intro h0
      have : 5 ∣ Nat.gcd n 20 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
      rw [hc] at this; omega
    have h51 : n % 5 ≠ 1 := fun h => hl 5 (by norm_num) (by norm_num) (by norm_num) (by unfold Nat.ModEq; omega)
    have hlt : n % (4 * 5) < 20 := by omega
    rw [show ((5 : ℕ) : ℤ) = 5 by norm_num] at hJ hm
    rw [hJ] at hm
    have hmod : n % 20 = n % (4 * 5) := by norm_num
    rw [← hmod] at hm
    have e4 : (n % 20) % 4 = 3 := by omega
    have e50 : (n % 20) % 5 ≠ 0 := by omega
    have e51 : (n % 20) % 5 ≠ 1 := by omega
    have hlt20 : n % 20 < 20 := Nat.mod_lt _ (by norm_num)
    clear hmod hlt h5 h51 hc h4 hl hJ hodd
    generalize n % 20 = k at *
    interval_cases k <;> first | omega | (norm_num at hm)
  have e0 := key _ (hu 0).1 (hu 0).2
  have e1 := key _ (hu 1).1 (hu 1).2
  have e2 := key _ (hu 2).1 (hu 2).2
  rw [Fin.prod_univ_three] at hp
  unfold Nat.ModEq at hp
  rw [Nat.mul_mod, Nat.mul_mod (u 0), e0, e1, e2] at hp
  omega

end Control5cd
