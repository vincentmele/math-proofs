/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210h_exponent`, Prove2Me theorem 5d49d222-d4d8-546a-a2b3-d67f84b90ae2
  https://prove2.me/theorems/5d49d222-d4d8-546a-a2b3-d67f84b90ae2
Submission baefa3be-9cc8-4e98-a887-46486c7cf30a by vincentmele,
  submitted 2026-12-24 16:57 UTC, accepted 2026-12-24 16:58 UTC.
Statement by vincentmele, published 2026-12-24 16:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210h_exponent`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P210h

private lemma gcd_lcm_eq {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hga : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_right hc
  have hgb : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_right hc
  apply Nat.eq_of_factorization_eq
  · exact Nat.gcd_ne_zero_right hc
  · exact Nat.lcm_ne_zero hga hgb
  intro q
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) hc, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hga hgb, Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

private lemma modEq_gcd_lcm {a b c x y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : x ≡ y [MOD Nat.gcd a c]) (h2 : x ≡ y [MOD Nat.gcd b c]) :
    x ≡ y [MOD Nat.gcd (Nat.lcm a b) c] := by
  rw [gcd_lcm_eq ha hb hc]
  rw [Nat.modEq_iff_dvd] at h1 h2 ⊢
  rw [Int.natCast_dvd] at h1 h2 ⊢
  exact Nat.lcm_dvd h1 h2

private lemma crt_aux {ι : Type*} (s : Finset ι) (a m : ι → ℕ) (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (m i) (m j)]) :
    ∃ x M : ℕ, M ≠ 0 ∧ (∀ i ∈ s, x ≡ a i [MOD m i]) ∧ (∀ i ∈ s, m i ∣ M) ∧
      ∀ c y : ℕ, c ≠ 0 → (∀ i ∈ s, x ≡ y [MOD Nat.gcd (m i) c]) → x ≡ y [MOD Nat.gcd M c] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simp, by simp, fun c y _ _ => by simp [Nat.modEq_one]⟩
  | insert j s hj ih =>
    obtain ⟨x, M, hM, hx, hdvd, hinv⟩ := ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
      (fun i hi i' hi' => hc i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi'))
    have hmj : m j ≠ 0 := hm j (Finset.mem_insert_self j s)
    have key : x ≡ a j [MOD Nat.gcd M (m j)] := by
      apply hinv (m j) (a j) hmj
      intro i hi
      have h1 : x ≡ a i [MOD Nat.gcd (m i) (m j)] :=
        (hx i hi).of_dvd (Nat.gcd_dvd_left _ _)
      exact h1.trans (hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self j s))
    obtain ⟨y, hy1, hy2⟩ := Nat.chineseRemainder' key
    refine ⟨y, Nat.lcm M (m j), Nat.lcm_ne_zero hM hmj, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hy2
      · exact ((hy1.of_dvd (hdvd i hi)).trans (hx i hi))
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Nat.dvd_lcm_right _ _
      · exact (hdvd i hi).trans (Nat.dvd_lcm_left _ _)
    · intro c y' hc0 hyp
      apply modEq_gcd_lcm hM hmj hc0
      · have hxy : x ≡ y' [MOD Nat.gcd M c] := by
          apply hinv c y' hc0
          intro i hi
          have h1 : y ≡ x [MOD Nat.gcd (m i) c] :=
            (hy1.of_dvd (hdvd i hi)).of_dvd (Nat.gcd_dvd_left _ _)
          exact h1.symm.trans (hyp i (Finset.mem_insert_of_mem hi))
        exact (hy1.of_dvd (Nat.gcd_dvd_left _ _)).trans hxy
      · exact hyp j (Finset.mem_insert_self j s)

private lemma crt_pairwise {ι : Type*} (s : Finset ι) (a m : ι → ℕ) (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (m i) (m j)]) :
    ∃ x, ∀ i ∈ s, x ≡ a i [MOD m i] := by
  obtain ⟨x, M, _, hx, _⟩ := crt_aux s a m hm hc
  exact ⟨x, hx⟩

private lemma pow_modEq_pow_mod {p g i : ℕ} (hp : 2 ≤ p) :
    p ^ i ≡ p ^ (i % g) [MOD p ^ g - 1] := by
  have h1 : 1 ≤ p ^ g := Nat.one_le_pow _ _ (by omega)
  have hone : p ^ g ≡ 1 [MOD p ^ g - 1] :=
    ((Nat.modEq_iff_dvd' h1).2 dvd_rfl).symm
  have hq : (p ^ g) ^ (i / g) ≡ 1 ^ (i / g) [MOD p ^ g - 1] := hone.pow _
  have : p ^ i = (p ^ g) ^ (i / g) * p ^ (i % g) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod i g]
  rw [this]
  simpa using hq.mul_right (p ^ (i % g))

private lemma modEq_exp_of_modEq_pow {p g i j : ℕ} (hp : 2 ≤ p) (hg : 1 ≤ g)
    (h : p ^ i ≡ p ^ j [MOD p ^ g - 1]) : i ≡ j [MOD g] := by
  rcases Nat.eq_or_lt_of_le hg with rfl | hg2
  · simp [Nat.modEq_one]
  have h' : p ^ (i % g) ≡ p ^ (j % g) [MOD p ^ g - 1] :=
    (pow_modEq_pow_mod hp).symm.trans (h.trans (pow_modEq_pow_mod hp))
  have hlt : ∀ a, a < g → p ^ a < p ^ g - 1 := by
    intro a ha
    have h1 : p ^ a ≤ p ^ (g - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : p ^ g = p * p ^ (g - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : 2 ≤ p ^ (g - 1) := by
      calc 2 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (g - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * p ^ (g - 1) ≤ p ^ g := by rw [h2]; exact Nat.mul_le_mul_right _ hp
    omega
  have e1 : p ^ (i % g) % (p ^ g - 1) = p ^ (i % g) := Nat.mod_eq_of_lt (hlt _ (Nat.mod_lt _ (by omega)))
  have e2 : p ^ (j % g) % (p ^ g - 1) = p ^ (j % g) := Nat.mod_eq_of_lt (hlt _ (Nat.mod_lt _ (by omega)))
  have : p ^ (i % g) = p ^ (j % g) := by
    have := h'
    unfold Nat.ModEq at this
    rw [e1, e2] at this
    exact this
  exact Nat.pow_right_injective hp this

private lemma modEq_pow_of_modEq_exp {p g i j : ℕ} (hp : 2 ≤ p) (h : i ≡ j [MOD g]) :
    p ^ i ≡ p ^ j [MOD p ^ g - 1] := by
  refine (pow_modEq_pow_mod hp).trans ?_
  rw [show i % g = j % g from h]
  exact (pow_modEq_pow_mod hp).symm

end P210h

theorem _root_.P2MRelease.sol_HigherCarmichael_p210h_exponent (m p k : ℕ) (hp : 2 ≤ p)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∃ i : ℕ, k ≡ p ^ i [MOD p ^ r - 1]) :
    ∃ J : ℕ, ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1] := by
  classical
  choose! i hi using h
  have hcompat : ∀ r ∈ Finset.Icc 1 m, ∀ s ∈ Finset.Icc 1 m,
      i r ≡ i s [MOD Nat.gcd r s] := by
    intro r hr s hs
    rw [Finset.mem_Icc] at hr hs
    have hg : 1 ≤ Nat.gcd r s := Nat.gcd_pos_of_pos_left _ (by omega)
    apply P210h.modEq_exp_of_modEq_pow (p := p) hp hg
    have h1 : p ^ (i r) ≡ k [MOD p ^ Nat.gcd r s - 1] :=
      ((hi r hr.1 hr.2).symm).of_dvd (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_left r s))
    have h2 : k ≡ p ^ (i s) [MOD p ^ Nat.gcd r s - 1] :=
      (hi s hs.1 hs.2).of_dvd (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_right r s))
    exact h1.trans h2
  obtain ⟨J, hJ⟩ := P210h.crt_pairwise (Finset.Icc 1 m) i (fun r => r)
    (fun r hr => by rw [Finset.mem_Icc] at hr; omega) hcompat
  refine ⟨J, fun r hr1 hr2 => ?_⟩
  have hr : r ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hr1, hr2⟩
  exact (hi r hr1 hr2).trans (P210h.modEq_pow_of_modEq_exp hp (hJ r hr).symm)
