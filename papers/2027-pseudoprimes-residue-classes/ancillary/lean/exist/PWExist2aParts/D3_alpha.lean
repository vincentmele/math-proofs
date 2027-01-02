import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import A
import C1
import D1
import D2

namespace PW2a

/-- What the core theorem needs (`PW2a.core`): a modulus `M` multiple of `m`, a class `R` with `R ≡ r (mod m)`,
an odd divisor `G` of `M` and `R`, and a representative `t ≡ ±1 (mod 12)` of the class of `R / G` modulo `M / G`
that is the inverse of `G` modulo `ℓ_a(G_a)`. -/
def Reduc (a r m : ℕ) : Prop :=
  ∃ M R G t : ℕ, 0 < M ∧ m ∣ M ∧ R ≡ r [MOD m] ∧ 0 < G ∧ Odd G ∧ G ∣ M ∧ G ∣ R ∧
    t ≡ R / G [MOD M / G] ∧ Nat.Coprime t (M / G) ∧ G * t ≡ 1 [MOD ell a (coprimePart a G)] ∧
    (t % 12 = 1 ∨ t % 12 = 11) ∧ G / coprimePart a G ∣ a

lemma coprime_g_ell' {a ρ M : ℕ} (hH : CondH a ρ M) :
    Nat.Coprime (Nat.gcd ρ M) (ell a (coprimePart a (Nat.gcd ρ M))) := by
  apply Nat.coprime_of_dvd
  intro q hq hqg hql
  have hqm : q ∣ M := hqg.trans (Nat.gcd_dvd_right ρ M)
  have hqr : q ∣ ρ := hqg.trans (Nat.gcd_dvd_left ρ M)
  have h1 : (q : ℤ) ∣ ((Nat.gcd (ell a (coprimePart a (Nat.gcd ρ M))) M : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hql hqm)
  have h2 : (q : ℤ) ∣ (ρ : ℤ) - 1 := h1.trans hH
  have h3 : (q : ℤ) ∣ (ρ : ℤ) := Int.natCast_dvd_natCast.mpr hqr
  have h4 : (q : ℤ) ∣ 1 := by have := dvd_sub h3 h2; simpa using this
  have h5 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h4
  exact hq.one_lt.ne' (by exact_mod_cast h5)

/-- The class of `r / g` modulo `m / g` and of `g⁻¹` modulo `ℓ_a(g_a)` (the paper, Theorem 8.1, Step 0). -/
lemma exists_alpha {a r m : ℕ} (hm : 0 < m) (hH : CondH a r m) :
    ∃ α : ℕ, α ≡ r / Nat.gcd r m [MOD m / Nat.gcd r m] ∧
      Nat.gcd r m * α ≡ 1 [MOD ell a (coprimePart a (Nat.gcd r m))] ∧
      Nat.Coprime α (m / Nat.gcd r m) ∧ Nat.Coprime α (ell a (coprimePart a (Nat.gcd r m))) := by
  have hcop := coprime_g_ell' hH
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hrm : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hcpne : coprimePart a (Nat.gcd r m) ≠ 0 := (cp_pos hg0.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (Nat.gcd r m)) := (cp_dvd_self hg0.ne').2.symm
  have hℓ0 : ell a (coprimePart a (Nat.gcd r m)) ≠ 0 := ell_ne_zero hcpne hcpc
  unfold CondH at hH
  generalize hℓ : ell a (coprimePart a (Nat.gcd r m)) = ℓ at *
  generalize hg : Nat.gcd r m = g at *
  obtain ⟨y, hy⟩ := exists_inv hcop
  have hmg0 : m / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) hgm) hg0).ne'
  have hcomp : r / g ≡ y [MOD Nat.gcd (m / g) ℓ] := by
    have hdm : Nat.gcd (m / g) ℓ ∣ m := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hgm)
    have hdl : Nat.gcd (m / g) ℓ ∣ ℓ := Nat.gcd_dvd_right _ _
    have hdh : ((Nat.gcd (m / g) ℓ : ℕ) : ℤ) ∣ (r : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hdl hdm)).trans hH
    have hr1 : 1 ≡ r [MOD Nat.gcd (m / g) ℓ] := Nat.modEq_iff_dvd.mpr (by simpa using hdh)
    have h2 : g * (r / g) ≡ g * y [MOD Nat.gcd (m / g) ℓ] := by
      rw [Nat.mul_div_cancel' hgr]
      exact hr1.symm.trans (hy.of_dvd hdl).symm
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_left hdl hcop.symm) h2
  obtain ⟨N, hN0, hN1, hN2, -⟩ :=
    exists_N hmg0 hℓ0 (Nat.one_ne_zero) hcomp hrm (coprime_of_mul_modEq_one hy).2
  refine ⟨N, hN1, ?_, ?_, ?_⟩
  · exact (hN2.mul_left g).trans hy
  · unfold Nat.Coprime; rw [hN1.gcd_eq]; exact hrm
  · unfold Nat.Coprime; rw [hN2.gcd_eq]; exact (coprime_of_mul_modEq_one hy).2

end PW2a
