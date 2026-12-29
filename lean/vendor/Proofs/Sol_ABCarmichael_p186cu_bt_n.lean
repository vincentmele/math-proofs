/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_bt_n`, Prove2Me theorem 64429211-fa81-5c9c-b085-b13ac7602aa7
  https://prove2.me/theorems/64429211-fa81-5c9c-b085-b13ac7602aa7
Submission 646b298f-7724-4224-99d6-1b6a0b702164 by vincentmele,
  submitted 2026-12-23 07:52 UTC, accepted 2026-12-23 07:54 UTC.
Statement by vincentmele, published 2026-12-23 07:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_bt_n`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_h_weight_lemma
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cu_cases (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∀ m : ℕ, ∃ v : ℕ, Nat.Coprime v (Nat.lcm m k₁) ∧
      (0 < hWeight c a k₁ r m → 1 ≤ m → ∀ p : ℕ, p.Prime → ((|a| + c + k₁ : ℤ) : ℝ) < p →
        (((p : ℤ) ≡ r [ZMOD k₁] ∧ (m : ℤ) ∣ (c : ℤ) * p - a) ↔ p ≡ v [MOD Nat.lcm m k₁])) := by
  obtain ⟨κ, γ, C, hκ, hA, -⟩ := h_weight_lemma c hc a ha hca k₁ hk₁ r hr
  intro m
  by_cases h : 0 < hWeight c a k₁ r m ∧ 1 ≤ m
  · obtain ⟨t, ht, hiff⟩ := (hA m h.2).1 h.1
    have hL : (0 : ℤ) < (Nat.lcm m k₁ : ℕ) := by
      have : 1 ≤ Nat.lcm m k₁ := Nat.lcm_pos (by omega) (by omega)
      exact_mod_cast this
    have hnn : 0 ≤ t % (Nat.lcm m k₁ : ℕ) := Int.emod_nonneg _ hL.ne'
    refine ⟨(t % (Nat.lcm m k₁ : ℕ)).toNat, ?_, ?_⟩
    · rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hnn]
      have : t % (Nat.lcm m k₁ : ℕ) = t + (Nat.lcm m k₁ : ℤ) * (-(t / (Nat.lcm m k₁ : ℕ))) := by
        rw [Int.emod_def]; ring
      rw [this]
      exact ht.add_mul_left_left _
    · intro _ _ p hp hpX
      have hX : (|a| + c + k₁ : ℤ) < p := by exact_mod_cast hpX
      rw [hiff p hp hX]
      have e : (((t % (Nat.lcm m k₁ : ℕ)).toNat : ℕ) : ℤ) = t % (Nat.lcm m k₁ : ℕ) := Int.toNat_of_nonneg hnn
      rw [← Int.natCast_modEq_iff, e]
      exact ⟨fun h => h.trans (Int.mod_modEq _ _).symm, fun h => h.trans (Int.mod_modEq _ _)⟩
  · exact ⟨1, Nat.coprime_one_left _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

private lemma p186cu_zero (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (m : ℕ) (hm : 1 ≤ m)
    (h0 : ¬ 0 < hWeight c a k₁ r m) :
    ∀ p : ℕ, p.Prime → ((|a| + c + k₁ : ℤ) : ℝ) < p →
      ¬ ((p : ℤ) ≡ r [ZMOD k₁] ∧ (m : ℤ) ∣ (c : ℤ) * p - a) := by
  obtain ⟨κ, γ, C, hκ, hA, -⟩ := h_weight_lemma c hc a ha hca k₁ hk₁ r hr
  have hnn : 0 ≤ hWeight c a k₁ r m := by
    unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  have hz : hWeight c a k₁ r m = 0 := le_antisymm (not_lt.mp h0) hnn
  intro p hp hpX ⟨h1, h2⟩
  have hX : (|a| + c + k₁ : ℤ) < p := by exact_mod_cast hpX
  exact ((hA m hm).2 hz p hp hX h1) h2

private lemma p186cu_conv (c : ℕ) (a lo hi : ℤ) (A B : ℕ) :
    ∀ s₀ ∈ (Finset.Ioc A B).filter (fun s : ℕ => lo < (c : ℤ) * s - a ∧ (c : ℤ) * s - a ≤ hi),
      ∀ s₁ ∈ (Finset.Ioc A B).filter (fun s : ℕ => lo < (c : ℤ) * s - a ∧ (c : ℤ) * s - a ≤ hi),
        ∀ s : ℕ, s₀ ≤ s → s ≤ s₁ →
          s ∈ (Finset.Ioc A B).filter (fun s : ℕ => lo < (c : ℤ) * s - a ∧ (c : ℤ) * s - a ≤ hi) := by
  intro s₀ h0 s₁ h1 s hs0 hs1
  rw [Finset.mem_filter, Finset.mem_Ioc] at h0 h1 ⊢
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · have : (s₀ : ℤ) ≤ s := by exact_mod_cast hs0
    have : (c : ℤ) * s₀ ≤ c * s := mul_le_mul_of_nonneg_left this (by positivity)
    linarith [h0.2.1]
  · have : (s : ℤ) ≤ s₁ := by exact_mod_cast hs1
    have : (c : ℤ) * s ≤ c * s₁ := mul_le_mul_of_nonneg_left this (by positivity)
    linarith [h1.2.2]

private lemma p186cu_win (S T : Finset ℕ)
    (hconv : ∀ s₀ ∈ S, ∀ s₁ ∈ S, ∀ s : ℕ, s₀ ≤ s → s ≤ s₁ → s ∈ S)
    (hpos : ∀ s ∈ S, 1 ≤ s) (hT : T ⊆ S) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ T, t < p ∧ (p : ℝ) ≤ t + S.card := by
  by_cases hSne : S.Nonempty
  · set s₀ := S.min' hSne with hs₀
    set s₁ := S.max' hSne with hs₁
    have hs₀S : s₀ ∈ S := Finset.min'_mem _ _
    have hs₁S : s₁ ∈ S := Finset.max'_mem _ _
    have hs01 : s₀ ≤ s₁ := Finset.min'_le _ _ hs₁S
    have hIcc : Finset.Icc s₀ s₁ ⊆ S := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      exact hconv s₀ hs₀S s₁ hs₁S s hs.1 hs.2
    have hZ : s₁ + 1 ≤ s₀ + S.card := by
      have := Finset.card_le_card hIcc
      rw [Nat.card_Icc] at this
      omega
    have h1 : 1 ≤ s₀ := hpos _ hs₀S
    refine ⟨(s₀ : ℝ) - 1, ?_, ?_⟩
    · have : (1 : ℝ) ≤ s₀ := by exact_mod_cast h1
      linarith
    · intro p hp
      have hpS := hT hp
      have hb1 : s₀ ≤ p := Finset.min'_le _ _ hpS
      have hb2 : p ≤ s₁ := Finset.le_max' _ _ hpS
      constructor
      · have : (s₀ : ℝ) ≤ p := by exact_mod_cast hb1
        linarith
      · have h3 : (p : ℝ) + 1 ≤ s₀ + S.card := by exact_mod_cast (by omega : p + 1 ≤ s₀ + S.card)
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨0, le_rfl, ?_⟩
    intro p hp
    have := hT hp
    rw [hSne] at this
    simp at this

private lemma p186cu_btcount (K σ : ℝ) (hσ : 0 < σ)
    (hK : ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + σ) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (L v : ℕ) (hL : 1 ≤ L) (hcop : Nat.Coprime v L) (t z : ℝ) (ht : 0 ≤ t) (hKz : K * (L : ℝ) ≤ z)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ (v : ℤ) [ZMOD L]) :
    (T.card : ℝ) ≤ (2 + σ) * z / ((Nat.totient L : ℝ) * Real.log (z / L)) := by
  have hcop' : IsCoprime (v : ℤ) (L : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact hcop
  have hbt := hK L (v : ℤ) t z hL hcop' ht hKz
  have hset : (T : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ (v : ℤ) [ZMOD L]} :=
    fun p hp => hT p hp
  have hfin : {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ (v : ℤ) [ZMOD L]}.Finite := by
    refine (Finset.finite_toSet (Finset.range (⌈t + z⌉₊ + 1))).subset ?_
    intro p hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Nat.le_ceil (t + z)
    have h2 : (p : ℝ) ≤ ⌈t + z⌉₊ := le_trans hp.2.2.1 this
    have : p ≤ ⌈t + z⌉₊ := by exact_mod_cast h2
    omega
  have hcnt : (T.card : ℝ) ≤
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ (v : ℤ) [ZMOD L]}.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hset hfin
  exact le_trans hcnt hbt

private theorem p186cu_bt_n_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (M : ℝ → ℝ)
    (hBT : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (σ : ℝ) (hσ : 0 < σ) (hση : 3 * σ < 1 / 2 - η) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x ^ (1 / 2 + η + σ)⌋₊ →
      (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊(2 : ℝ) * M x⌋₊ : Finset ℕ), (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
        (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) *
          (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n:= by
  choose v hvc hvi using p186cu_cases c hc a ha hca k₁ hk₁ r hr
  obtain ⟨K, hK⟩ := hBT σ hσ
  have hθ : 0 < 1 / 2 - η - 3 * σ := by linarith
  have hθ2 : 0 < 1 / 2 - η - 2 * σ := by linarith
  have hk : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  filter_upwards [eventually_ge_atTop (max 2 ((|a| + c + k₁ : ℤ) : ℝ)),
    (tendsto_rpow_atTop hσ).eventually_ge_atTop (k₁ : ℝ),
    (tendsto_rpow_atTop hθ2).eventually_ge_atTop (|K| * k₁)] with x hx2 hxσ hxK
  intro n hn1 hnN
  have hx2' : 2 ≤ x := le_trans (le_max_left _ _) hx2
  have hxX : ((|a| + c + k₁ : ℤ) : ℝ) ≤ x := le_trans (le_max_right _ _) hx2
  have hxpos : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  set P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]) with hP
  set I : Finset ℕ := Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ with hI
  set S : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊) with hS
  set T : Finset ℕ := P.filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a) with hT
  set ζ : ℝ := x ^ (1 - σ) with hζ
  have hζpos : 0 < ζ := Real.rpow_pos_of_pos hxpos _
  set L : ℕ := Nat.lcm n k₁ with hL
  have hLpos : 1 ≤ L := Nat.lcm_pos (by omega) (by omega)
  have hLle : L ≤ n * k₁ := by
    have e := Nat.gcd_mul_lcm n k₁
    have hg : 1 ≤ Nat.gcd n k₁ := Nat.gcd_pos_of_pos_left _ (by omega)
    calc L = 1 * L := by ring
      _ ≤ Nat.gcd n k₁ * L := Nat.mul_le_mul_right _ hg
      _ = n * k₁ := e
  have hnR : (n : ℝ) ≤ x ^ (1 / 2 + η + σ) :=
    (Nat.cast_le.mpr hnN).trans (Nat.floor_le (by positivity))
  have hLR : (L : ℝ) ≤ k₁ * x ^ (1 / 2 + η + σ) := by
    have h1 : (L : ℝ) ≤ n * k₁ := by exact_mod_cast hLle
    nlinarith [hnR, hk]
  have hLpos' : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hxe : 0 < x ^ (1 / 2 + η + σ) := Real.rpow_pos_of_pos hxpos _
  have hζL : x ^ (1 / 2 - η - 3 * σ) ≤ ζ / L := by
    rw [le_div_iff₀ hLpos']
    have e1 : ζ = x ^ (1 / 2 - η - 3 * σ) * x ^ σ * x ^ (1 / 2 + η + σ) := by
      rw [hζ, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
    rw [e1]
    have h0 : 0 < x ^ (1 / 2 - η - 3 * σ) := Real.rpow_pos_of_pos hxpos _
    calc x ^ (1 / 2 - η - 3 * σ) * L ≤ x ^ (1 / 2 - η - 3 * σ) * (k₁ * x ^ (1 / 2 + η + σ)) :=
          mul_le_mul_of_nonneg_left hLR h0.le
      _ ≤ x ^ (1 / 2 - η - 3 * σ) * (x ^ σ * x ^ (1 / 2 + η + σ)) := by
          apply mul_le_mul_of_nonneg_left _ h0.le
          exact mul_le_mul_of_nonneg_right hxσ hxe.le
      _ = _ := by ring
  have hKL : K * L ≤ ζ := by
    have e1 : ζ = x ^ (1 / 2 - η - 2 * σ) * x ^ (1 / 2 + η + σ) := by
      rw [hζ, ← Real.rpow_add hxpos]; congr 1; ring
    rw [e1]
    calc K * (L : ℝ) ≤ |K| * (k₁ * x ^ (1 / 2 + η + σ)) := by
          calc K * (L : ℝ) ≤ |K| * L := mul_le_mul_of_nonneg_right (le_abs_self K) hLpos'.le
            _ ≤ |K| * (k₁ * x ^ (1 / 2 + η + σ)) := mul_le_mul_of_nonneg_left hLR (abs_nonneg K)
      _ = (|K| * k₁) * x ^ (1 / 2 + η + σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hxK hxe.le
  have hhnn : 0 ≤ hWeight c a k₁ r n := by
    unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  have hRHS : 0 ≤ (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * ((S.card : ℝ) + ζ) * hWeight c a k₁ r n := by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    positivity
  have hpx : ∀ p ∈ P, x < p := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_Ioc] at hp
    have := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
    linarith
  have hmem : ∀ p ∈ T, p ∈ S := by
    intro p hp
    rw [hT, Finset.mem_filter] at hp
    obtain ⟨hpP, hdvd, m, hmI, hmn⟩ := hp
    have hpP' := hpP
    rw [hP, Finset.mem_filter, Finset.mem_Ioc] at hpP'
    have hmI' := hmI
    rw [hI, Finset.mem_Ioc] at hmI'
    rw [hS, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨hpP'.1, ?_, ?_⟩
    · rw [← hmn]
      have : ((⌊M x⌋₊ : ℕ) : ℤ) < m := by exact_mod_cast hmI'.1
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn1
      nlinarith
    · rw [← hmn]
      have : (m : ℤ) ≤ ((⌊2 * M x⌋₊ : ℕ) : ℤ) := by exact_mod_cast hmI'.2
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn1
      nlinarith
  by_cases hpos : 0 < hWeight c a k₁ r n
  · have hiff := hvi n hpos hn1
    have hSpos : ∀ s ∈ S, 1 ≤ s := by
      intro s hs
      rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hs
      omega
    obtain ⟨t, ht0, htw⟩ := p186cu_win S T
      (p186cu_conv c a ((n : ℤ) * ⌊M x⌋₊) ((n : ℤ) * ⌊2 * M x⌋₊) ⌊x⌋₊ ⌊2 * x⌋₊) hSpos
      (fun p hp => hmem p hp)
    set z : ℝ := max (S.card : ℝ) ζ with hz
    have hzζ : ζ ≤ z := le_max_right _ _
    have hKz : K * (L : ℝ) ≤ z := le_trans hKL hzζ
    have hbt := p186cu_btcount K σ hσ hK L (v n) hLpos (hvc n) t z ht0 hKz T (by
      intro p hp
      have hpS := htw p hp
      have hp0 := hp
      rw [hT, Finset.mem_filter] at hp0
      have hpp := hp0.1
      have hpp' := hpp
      rw [hP, Finset.mem_filter] at hpp'
      refine ⟨hpp'.2.1, hpS.1, le_trans hpS.2 (by have := le_max_left (S.card : ℝ) ζ; linarith), ?_⟩
      exact (Int.natCast_modEq_iff).mpr ((hiff p hpp'.2.1 (by linarith [hpx p hpp])).mp ⟨hpp'.2.2, hp0.2.1⟩))
    have hlog : (1 / 2 - η - 3 * σ) * Real.log x ≤ Real.log (z / L) := by
      have h1 : x ^ (1 / 2 - η - 3 * σ) ≤ z / L :=
        le_trans hζL (div_le_div_of_nonneg_right hzζ hLpos'.le)
      have := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) h1
      rwa [Real.log_rpow hxpos] at this
    have hφ : (0 : ℝ) < Nat.totient L := by exact_mod_cast Nat.totient_pos.mpr hLpos
    refine le_trans hbt ?_
    have hh : hWeight c a k₁ r n = 1 / (Nat.totient L : ℝ) := by
      unfold hWeight at hpos ⊢
      split_ifs at hpos ⊢ with hh
      · rfl
      · exact absurd hpos (lt_irrefl _)
    rw [hh]
    have hzle : z ≤ (S.card : ℝ) + ζ := max_le (by linarith [hζpos]) (by have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _; linarith)
    have h1 : (2 + σ) * z / ((Nat.totient L : ℝ) * Real.log (z / L)) ≤
        (2 + σ) * z / ((Nat.totient L : ℝ) * ((1 / 2 - η - 3 * σ) * Real.log x)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlog hφ.le
    refine le_trans h1 ?_
    have h2 : (2 + σ) * z / ((Nat.totient L : ℝ) * ((1 / 2 - η - 3 * σ) * Real.log x)) ≤
        (2 + σ) * ((S.card : ℝ) + ζ) / ((Nat.totient L : ℝ) * ((1 / 2 - η - 3 * σ) * Real.log x)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hzle (by positivity)
    refine le_trans h2 (le_of_eq ?_)
    field_simp
  · have hz := p186cu_zero c hc a ha hca k₁ hk₁ r hr n hn1 hpos
    have : T = ∅ := by
      rw [hT, Finset.filter_eq_empty_iff]
      intro p hp hh
      have hp' := hp
      rw [hP, Finset.mem_filter] at hp'
      exact hz p hp'.2.1 (by linarith [hpx p hp]) ⟨hp'.2.2, hh.1⟩
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero]; exact hRHS

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_bt_n (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (M : ℝ → ℝ)
    (hBT : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)))
    (σ : ℝ) (hσ : 0 < σ) (hση : 3 * σ < 1 / 2 - η) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x ^ (1 / 2 + η + σ)⌋₊ →
      (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊(2 : ℝ) * M x⌋₊ : Finset ℕ), (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
        (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) *
          (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n :=
  p186cu_bt_n_aux c hc a ha hca k₁ hk₁ r hr η M hBT σ hσ hση
