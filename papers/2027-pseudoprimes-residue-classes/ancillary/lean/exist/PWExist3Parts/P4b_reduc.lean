import Mathlib
import PWExistStatement
import PWExist2b78
import PWExist2bProp74
import PWExist2a
import PWBases
import P1_chi
import P2a_adm
import P2b_flip
import P2c_l77
import P3_core
import P4a_defs

namespace PW2a

/-- What `core_even` needs (`PW2a.core_even`): a modulus `M` multiple of `m`, a class `R ≡ r (mod m)`, an even divisor `G` of `M`
and `R`, a representative `t` of the class of `R / G` modulo `M / G` with `G t ≡ 1 (mod L)` for a multiple `L` of `ℓ_a(G_a)`,
`t` prime to `2a`, and (R★) for `t` modulo `Q = lcm(M/G, L, 4a)` with `χ_a` (Lemma 7.7). -/
def ReducEven (a r m : ℕ) : Prop :=
  ∃ M R G t L Q : ℕ, 0 < M ∧ m ∣ M ∧ R ≡ r [MOD m] ∧ 0 < G ∧ Even G ∧ G ∣ M ∧ G ∣ R ∧
    t ≡ R / G [MOD M / G] ∧ Nat.Coprime t (M / G) ∧ L ≠ 0 ∧ ell a (coprimePart a G) ∣ L ∧
    G * t ≡ 1 [MOD L] ∧ Nat.Coprime t (2 * a) ∧ G / coprimePart a G ∣ a ∧
    Q = Nat.lcm (Nat.lcm (M / G) L) (4 * a) ∧
    ∃ (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q), PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ)

/-- The packaging of `ReducEven`: the modulus `M = m D`, the divisor `G = g D` (`D ≥ 1`), `R = g D t`. -/
lemma reduc_pack {a r m g D t L Q : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hgdef : Nat.gcd r m = g) (hD : 0 < D)
    (hgev : Even g) (htA : D * t ≡ r / g [MOD m / g]) (htc : Nat.Coprime t (m / g)) (hL0 : L ≠ 0)
    (hL : ell a (coprimePart a (g * D)) ∣ L) (htl : g * D * t ≡ 1 [MOD L]) (hta : Nat.Coprime t (2 * a))
    (hcg : (g * D) / coprimePart a (g * D) ∣ a)
    (hQdef : Q = Nat.lcm (Nat.lcm (m / g) L) (4 * a)) (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q)
    (hR : PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ)) : ReducEven a r m := by
  have hg0 : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_right r hm
  have hgm : g ∣ m := hgdef ▸ Nat.gcd_dvd_right r m
  have hgr : g ∣ r := hgdef ▸ Nat.gcd_dvd_left r m
  have hMG : m * D / (g * D) = m / g := Nat.mul_div_mul_right m g hD
  have hRG : g * D * t / (g * D) = t := Nat.mul_div_cancel_left t (Nat.mul_pos hg0 hD)
  refine ⟨m * D, g * D * t, g * D, t, L, Q, Nat.mul_pos hm hD, dvd_mul_right _ _, ?_, Nat.mul_pos hg0 hD,
    hgev.mul_right D, mul_dvd_mul_right hgm D, dvd_mul_right _ _, ?_, ?_, hL0, hL, htl, hta, hcg, ?_,
    hQ4, hQ0, hR⟩
  · have h3 := htA.mul_left' g
    rw [Nat.mul_div_cancel' hgm, Nat.mul_div_cancel' hgr] at h3
    calc g * D * t = g * (D * t) := by ring
      _ ≡ r [MOD m] := h3
  · rw [hMG, hRG]
  · rw [hMG]; exact htc
  · rw [hMG]; exact hQdef

lemma nat_modEq_mul_left_eq {a b c : ℕ} : a * b * c = a * (b * c) := by ring

lemma r1_flip_dec5 : ∀ x : Fin 12, ∀ y : Fin 12, (5 * x.val) % 12 = y.val → y.val % 3 ≠ 0 → y.val % 2 = 1 →
    ¬ (y.val % 3 = 1 ↔ y.val % 4 = 1) → (x.val % 3 = 1 ↔ x.val % 4 = 1) := by decide

lemma r1_flip_dec7 : ∀ x : Fin 12, ∀ y : Fin 12, (7 * x.val) % 12 = y.val → y.val % 3 ≠ 0 → y.val % 2 = 1 →
    ¬ (y.val % 3 = 1 ↔ y.val % 4 = 1) → (x.val % 3 = 1 ↔ x.val % 4 = 1) := by decide

lemma r1_flip {p t β : ℕ} (hp : p % 12 = 5 ∨ p % 12 = 7) (h : p * t ≡ β [MOD 12])
    (hβ3 : β % 3 ≠ 0) (hβ2 : β % 2 = 1) (hn : ¬ (β % 3 = 1 ↔ β % 4 = 1)) : t % 3 = 1 ↔ t % 4 = 1 := by
  have h12 : (p * t) % 12 = β % 12 := h
  rw [Nat.mul_mod] at h12
  have ex : (t % 12) % 3 = t % 3 := by omega
  have ex4 : (t % 12) % 4 = t % 4 := by omega
  have ey : (β % 12) % 3 = β % 3 := by omega
  have ey4 : (β % 12) % 4 = β % 4 := by omega
  have ey2 : (β % 12) % 2 = β % 2 := by omega
  have key : ∀ (x y : Fin 12), x.val = t % 12 → y.val = β % 12 →
      (p % 12 * (t % 12)) % 12 = β % 12 → (t % 3 = 1 ↔ t % 4 = 1) := by
    intro x y hx hy h12'
    rw [← ex, ← ex4, ← hx]
    rw [← ey, ← ey4, ← hy] at hn
    rw [← ey] at hβ3
    rw [← ey2] at hβ2
    rw [← hy] at hβ3 hβ2
    rcases hp with h5 | h5
    · rw [h5, ← hx, ← hy] at h12'
      exact r1_flip_dec5 x y h12' (by simpa using hβ3) (by simpa using hβ2) hn
    · rw [h5, ← hx, ← hy] at h12'
      exact r1_flip_dec7 x y h12' (by simpa using hβ3) (by simpa using hβ2) hn
  exact key ⟨t % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨β % 12, Nat.mod_lt _ (by norm_num)⟩ rfl rfl h12

set_option maxHeartbeats 1000000 in
/-- Step 0 and Step 1 of the paper, Theorem 9.1 (with Lemma 7.9' in place of Lemma 7.9, for `R1Good` bases) and Lemma 7.7: the reduction of a
class `r mod m` with `g` even that satisfies (i) and (iii★) to the hypotheses of the core theorem. -/
theorem reduc_even (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hcov : EvenCovered a)
    (hev : Even (Nat.gcd r m)) (hIII : CondIIIstar' a r m) : ReducEven a r m := by
  have ha0 : 0 < a := by omega
  have hAS : AStruct a := astruct_of_evenCovered ha0 hcov
  obtain ⟨u, hu0, hu2a, huc, hG1, hℓodd, hGℓ, β, hβ0, hβ2a, hβu, hβℓ, hJβ⟩ := hIII hev
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hgm := Nat.gcd_dvd_right r m
  have hgr := Nat.gcd_dvd_left r m
  have hrA : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  generalize hgdef : Nat.gcd r m = g at *
  have hG0pos : 0 < g * u := Nat.mul_pos hg0 hu0
  have hcpne : coprimePart a (g * u) ≠ 0 := (cp_pos hG0pos.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (g * u)) := (cp_dvd_self hG0pos.ne').2.symm
  have hℓ0 : ell a (coprimePart a (g * u)) ≠ 0 := ell_ne_zero hcpne hcpc
  obtain ⟨hβℓc, hGℓc⟩ := coprime_of_mul_modEq_one hβℓ
  have hcg0 : (g * u) / coprimePart a (g * u) ∣ a := (condG_iff hG0pos.ne' ha0.ne').mpr hG1
  have hAm : g * (m / g) = m := Nat.mul_div_cancel' hgm
  have hA0 : m / g ≠ 0 := by intro h; rw [h] at hAm; omega
  have hβA : Nat.Coprime β (m / g) := by
    have : Nat.Coprime (β * u) (m / g) := by
      unfold Nat.Coprime; rw [hβu.gcd_eq]; exact hrA
    exact (Nat.coprime_mul_iff_left.mp this).1
  generalize hℓdef : ell a (coprimePart a (g * u)) = ℓ0 at *
  set A := m / g with hA
  set q0 := Nat.lcm (Nat.lcm A ℓ0) (4 * a) with hq0
  have hq0pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero hA0 hℓ0) (by omega))
  have h4aq0 : 4 * a ∣ q0 := Nat.dvd_lcm_right _ _
  have hAq0 : A ∣ q0 := (Nat.dvd_lcm_left A ℓ0).trans (Nat.dvd_lcm_left _ _)
  have hℓq0 : ℓ0 ∣ q0 := (Nat.dvd_lcm_right A ℓ0).trans (Nat.dvd_lcm_left _ _)
  have hβ4a : Nat.Coprime β (4 * a) := coprime_four_mul' hβ2a
  have hβq0 : Nat.Coprime β q0 := coprime_lcm (coprime_lcm hβA hβℓc) hβ4a
  by_cases hR1 : 3 ∣ q0 → (β % 3 = 1 ↔ β % 4 = 1)
  · -- (R1) holds: no auxiliary prime
    refine reduc_pack ha hm hgdef hu0 hev (by simpa [mul_comm] using hβu) hβA hℓ0 (by rw [hℓdef]) ?_ hβ2a
      hcg0 rfl h4aq0 hq0pos ?_
    · calc g * u * β = β * (g * u) := by ring
        _ ≡ 1 [MOD ℓ0] := hβℓ
    · exact lemma77_nat h94 h4aq0 hq0pos hAS hβq0 hJβ hR1
  · -- (R1) fails: one auxiliary prime `p₀ ≡ 5` or `7 (mod 12)` of odd order (Lemma 7.9')
    obtain ⟨h3q0, hnR1⟩ := _root_.not_imp.mp hR1
    rcases hcov with ⟨c, hc⟩ | ⟨hRg, h5, h15⟩
    · exact absurd (fun _ => r1_of_three hc hβ2a hJβ) hR1
    obtain ⟨b, e, hb, he, hbe, hcase⟩ := hRg
    have hb12 : b % 12 ≠ 0 := by
      rcases hcase with ⟨h0, -⟩ | ⟨-, h0, -⟩ <;> exact h0
    obtain ⟨k, p0, hk, hp0, hkN, hk5, hp0_12, hp0k, hp0a, -, hordk⟩ :=
      lemma79Prime b e a (q0 + g * u + a + 12) hb he hbe.symm hb12
    have hkord : orderOf (a : ZMod p0) = k := hordk hcase
    have hk_q0 : q0 < k := by omega
    have hk_G : g * u < k := by omega
    have hp0k' : k < p0 := lt_of_mod_eq_one hp0.two_le hp0k
    have hkodd : Odd k := hk.odd_of_ne_two (by omega)
    have hp0odd : Odd p0 := Nat.odd_iff.mpr (by omega)
    have hpa : ¬ p0 ∣ a := fun h => hp0a (dvd_mul_of_dvd_right h 6)
    have hp0q0 : Nat.Coprime p0 q0 := (coprime_of_le hp0 hq0pos (by omega)).symm
    have hqk : Nat.Coprime q0 k := coprime_of_le hk hq0pos hk_q0
    have hp0k_c : Nat.Coprime p0 k := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hp0k]
      simp
    have hG0k : Nat.Coprime (g * u) k := coprime_of_le hk hG0pos hk_G
    have hG1k : Nat.Coprime (g * u * p0) k := Nat.Coprime.mul_left hG0k hp0k_c
    have hℓ0k : Nat.Coprime ℓ0 k :=
      coprime_of_le hk (Nat.pos_of_ne_zero hℓ0) (lt_of_le_of_lt (Nat.le_of_dvd hq0pos hℓq0) hk_q0)
    have hG0p0 : Nat.Coprime (coprimePart a (g * u)) p0 := by
      have hle : coprimePart a (g * u) ≤ g * u := Nat.le_of_dvd hG0pos (cp_dvd_self hG0pos.ne').1
      exact (coprime_of_le hp0 (cp_pos hG0pos.ne') (by omega)).symm.symm
    obtain ⟨Einv, hEinv⟩ := exists_inv hp0q0
    obtain ⟨y, hy⟩ := exists_inv hG1k
    obtain ⟨t1, ht1q, ht1k⟩ := Nat.chineseRemainder hqk (β * Einv) y
    have hp0t : p0 * t1 ≡ β [MOD q0] := by
      calc p0 * t1 ≡ p0 * (β * Einv) [MOD q0] := ht1q.mul_left p0
        _ = β * (p0 * Einv) := by ring
        _ ≡ β * 1 [MOD q0] := hEinv.mul_left β
        _ = β := mul_one β
    have htk : g * u * p0 * t1 ≡ 1 [MOD k] := (ht1k.mul_left _).trans hy
    -- the class of `t1`
    have hp0tA : p0 * t1 ≡ β [MOD A] := hp0t.of_dvd hAq0
    have hp0tℓ : p0 * t1 ≡ β [MOD ℓ0] := hp0t.of_dvd hℓq0
    have hp0t4a : p0 * t1 ≡ β [MOD 4 * a] := hp0t.of_dvd h4aq0
    have hp0t12 : p0 * t1 ≡ β [MOD 12] := by
      have h4q : 4 ∣ q0 := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans h4aq0
      have h12 : 12 ∣ q0 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) h3q0 h4q
      exact hp0t.of_dvd h12
    have hp0t_cop : Nat.Coprime (p0 * t1) (4 * a) := by
      unfold Nat.Coprime; rw [hp0t4a.gcd_eq]; exact hβ4a
    have ht14a : Nat.Coprime t1 (4 * a) := (Nat.coprime_mul_iff_left.mp hp0t_cop).2
    have ht12a : Nat.Coprime t1 (2 * a) :=
      Nat.Coprime.coprime_dvd_right (show 2 * a ∣ 4 * a from ⟨2, by ring⟩) ht14a
    have ht1odd : Odd t1 := Nat.coprime_two_right.mp
      (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) ht12a)
    have ht1A : Nat.Coprime t1 A := by
      have : Nat.Coprime (p0 * t1) A := by
        unfold Nat.Coprime; rw [hp0tA.gcd_eq]; exact hβA
      exact (Nat.coprime_mul_iff_left.mp this).2
    -- the Jacobi symbol
    have hJp0 : jacobiSym (a : ℤ) p0 = 1 := by
      apply PW.jac_prime_of_odd_order hp0 hpa
      show Odd (orderOf (a : ZMod p0))
      rw [hkord]; exact hkodd
    have hJ1 : jacobiSym (a : ℤ) t1 = 1 := by
      have h1 : jacobiSym (a : ℤ) (p0 * t1) = jacobiSym (a : ℤ) β := jac_congr (hp0odd.mul ht1odd)
        (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ2a)) hp0t4a
      rw [jacobiSym.mul_right' _ hp0.ne_zero (by rintro rfl; simp at ht1odd), hJp0, one_mul, hJβ] at h1
      exact h1
    -- (R1) for `t1`
    have hR1' : t1 % 3 = 1 ↔ t1 % 4 = 1 := by
      have hβ3ne : β % 3 ≠ 0 := by
        intro h
        have h3 : 3 ∣ Nat.gcd β q0 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h3q0
        rw [hβq0.gcd_eq_one] at h3
        omega
      have hβ2ne : β % 2 = 1 := Nat.odd_iff.mp
        (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ2a))
      exact r1_flip hp0_12 hp0t12 hβ3ne hβ2ne hnR1
    -- the new data
    set L1 := ℓ0 * k with hL1
    have hL10 : L1 ≠ 0 := Nat.mul_ne_zero hℓ0 hk.ne_zero
    have hcpG1 : coprimePart a (g * (u * p0)) = coprimePart a (g * u) * p0 := by
      rw [← mul_assoc, cp_mul hG0pos.ne' hp0.ne_zero, cp_of_coprime hp0.ne_zero
        ((Nat.Prime.coprime_iff_not_dvd hp0).mpr hpa)]
    have hL1dvd : ell a (coprimePart a (g * (u * p0))) ∣ L1 := by
      rw [hcpG1]
      apply ell_dvd_iff.mpr
      apply (Nat.modEq_and_modEq_iff_modEq_mul hG0p0).mp
      refine ⟨ell_dvd_iff.mp ?_, ?_⟩
      · rw [hℓdef]; exact dvd_mul_right _ _
      · haveI : Fact p0.Prime := ⟨hp0⟩
        have h1 : orderOf (a : ZMod p0) ∣ L1 := by rw [hkord]; exact dvd_mul_left _ _
        have h2 : (a : ZMod p0) ^ L1 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
        have : ((a ^ L1 : ℕ) : ZMod p0) = ((1 : ℕ) : ZMod p0) := by simpa using h2
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this
    have hcg1 : (g * (u * p0)) / coprimePart a (g * (u * p0)) ∣ a := by
      rw [hcpG1, ← mul_assoc, Nat.mul_div_mul_right _ _ hp0.pos]
      exact hcg0
    have hG1t : g * (u * p0) * t1 ≡ 1 [MOD L1] := by
      have e : g * (u * p0) * t1 = g * u * (p0 * t1) := by ring
      rw [e]
      apply (Nat.modEq_and_modEq_iff_modEq_mul hℓ0k).mp
      refine ⟨?_, ?_⟩
      · calc g * u * (p0 * t1) ≡ g * u * β [MOD ℓ0] := hp0tℓ.mul_left _
          _ = β * (g * u) := by ring
          _ ≡ 1 [MOD ℓ0] := hβℓ
      · have e2 : g * u * (p0 * t1) = g * u * p0 * t1 := by ring
        rw [e2]; exact htk
    have ht1L1 : Nat.Coprime t1 L1 := (coprime_of_mul_modEq_one hG1t).2
    have hQ1def : Nat.lcm (Nat.lcm A L1) (4 * a) = Nat.lcm (Nat.lcm A L1) (4 * a) := rfl
    have hQ1_4 : 4 * a ∣ Nat.lcm (Nat.lcm A L1) (4 * a) := Nat.dvd_lcm_right _ _
    have hQ1_0 : 0 < Nat.lcm (Nat.lcm A L1) (4 * a) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero hA0 hL10) (by omega))
    have ht1Q : Nat.Coprime t1 (Nat.lcm (Nat.lcm A L1) (4 * a)) := coprime_lcm (coprime_lcm ht1A ht1L1) ht14a
    have hR : PW.RStarChi (Nat.lcm (Nat.lcm A L1) (4 * a)) (chiA a _ hQ1_4 hQ1_0) (t1 : ℤ) :=
      lemma77_nat h94 hQ1_4 hQ1_0 hAS ht1Q hJ1 (fun _ => hR1')
    refine reduc_pack ha hm hgdef (Nat.mul_pos hu0 hp0.pos) hev ?_ ht1A hL10 hL1dvd hG1t ht12a hcg1 rfl hQ1_4 hQ1_0 hR
    -- `u p₀ t₁ ≡ r / g (mod m / g)`
    have e : u * p0 * t1 = u * (p0 * t1) := by ring
    rw [e]
    calc u * (p0 * t1) ≡ u * β [MOD A] := hp0tA.mul_left u
      _ = β * u := by ring
      _ ≡ r / g [MOD A] := hβu

end PW2a
