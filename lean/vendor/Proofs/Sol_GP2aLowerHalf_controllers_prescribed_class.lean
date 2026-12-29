/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.controllers_prescribed_class`, Prove2Me theorem 7c5b6eed-f86d-5589-9dda-53aa1b57dc6b
  https://prove2.me/theorems/7c5b6eed-f86d-5589-9dda-53aa1b57dc6b
Submission 7cb7d27f-1a32-4152-aa2f-fa482038dccb by vincentmele,
  submitted 2026-12-27 13:42 UTC, accepted 2026-12-27 13:47 UTC.
Statement by vincentmele, published 2026-12-27 02:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_controllers_prescribed_class`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244f_engine
import Theorems.Thm_GP2aLowerHalf_p244f_combin
import Theorems.Thm_GP2aLowerHalf_p244f_numk
import Theorems.Thm_GP2aLowerHalf_p244f_kappa
import Theorems.Thm_GP2aLowerHalf_p244f_omega
import Theorems.Thm_GP2aLowerHalf_p244f_c4
import Theorems.Thm_GP2aLowerHalf_p244d_numt
import Theorems.Thm_ABCarmichaelOmega_p212e_count

open GP2aLowerHalf

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_controllers_prescribed_class (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∃ qs : Fin (ctrlKappa Y η P.card) → ℕ, Function.Injective qs ∧
        (∀ j, (qs j).Prime ∧ 0.55 * Y < qs j ∧ (qs j : ℝ) < 0.95 * Y ∧ ¬ qs j ∣ M) ∧
        ∃ P' : Finset ℕ, P' ⊆ P ∧ (∀ j, qs j ∉ P') ∧ P'.card = ctrlNPrime Y η P.card M ∧
          (ctrlLprime M qs : ℝ) ≤ ctrlD Y η P.card M ∧
          (∀ r ∈ P', Nat.Coprime r (ctrlLprime M qs) ∧ (r - 1) ∣ ctrlLprime M qs) ∧
          (∀ j, Nat.Coprime (qs j) (ctrlLprime M qs) ∧ (qs j - 1) ∣ ctrlLprime M qs) ∧
          ∀ g : ℤ, IsCoprime g (ctrlLprime M qs : ℤ) →
            ctrlBound Y η P.card M R ≤ (ctrlPairCount P' qs (ctrlLprime M qs) g R : ℝ) := by
  classical
  obtain ⟨C₁, X₀, hC₁, Heng⟩ := p244f_engine hGRH
  refine ⟨C₁, X₀, hC₁, ?_⟩
  intro Y η P M R hyp
  obtain ⟨⟨hY, hη0, hη4, hP, hN1, hM1, hMd⟩, hC1, ⟨hC2a, hC2b, hC2c⟩, ⟨hC3a, hC3b, hC3c, hC3d⟩, hC4⟩ := hyp
  have hX0 : X₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY16 : 16 ≤ Y := le_trans (le_max_right _ _) hY
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY1
  have hsq : Real.sqrt Y ≤ Y / 4 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hY16]
  have hsqpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  -- the data
  set κ : ℕ := ctrlKappa Y η P.card with hκdef
  set ω : ℕ := ctrlOmega0 Y M with hωdef
  set n' : ℕ := ctrlNPrime Y η P.card M with hn'def
  set D : ℝ := ctrlD Y η P.card M with hDdef
  have hκ35 : 35 ≤ κ := (p244f_kappa Y η P.card).1
  have hKb : ((κ : ℝ) + 1) * ctrlK Y η P.card * (0.71 : ℝ) ^ κ ≤ 1 / 100 := (p244f_kappa Y η P.card).2
  have hDeq : D = (M : ℝ) * Y ^ κ := rfl
  have hn'eq : n' = P.card - 3 * κ - ω := rfl
  clear_value κ ω n' D
  have hκ1 : 1 ≤ κ := by omega
  have hκR35 : (35 : ℝ) ≤ κ := by exact_mod_cast hκ35
  have hN0 : (0 : ℝ) < P.card := by exact_mod_cast hN1
  have hs : ((3 * κ + ω : ℕ) : ℝ) ≤ P.card / 4 := by
    push_cast
    nlinarith only [hC1, hη4, hN0]
  have hsN : 3 * κ + ω ≤ P.card := by
    have : ((3 * κ + ω : ℕ) : ℝ) ≤ P.card := by linarith
    exact_mod_cast this
  have hn'add : n' + (3 * κ + ω) = P.card := by omega
  have hn'R : (n' : ℝ) = P.card - ((3 * κ + ω : ℕ) : ℝ) := by
    have : (n' : ℝ) + ((3 * κ + ω : ℕ) : ℝ) = P.card := by exact_mod_cast hn'add
    linarith
  have hn'34 : 3 / 4 * (P.card : ℝ) ≤ n' := by linarith
  have hn'pos : (0 : ℝ) < n' := by linarith
  have hn'1 : 1 ≤ n' := by
    have : 0 < n' := by exact_mod_cast hn'pos
    omega
  -- R and m
  have hR2κ : 2 * κ ≤ R := hC3a
  have hR2κR : (2 * κ : ℝ) ≤ R := by exact_mod_cast hR2κ
  set m : ℕ := R - κ / 2 with hmdef
  have hmR : m + κ / 2 = R := by omega
  have hmRn : m ≤ R := by omega
  have hm1 : 1 ≤ m := by omega
  have hmR' : (m : ℝ) ≤ R := by exact_mod_cast hmRn
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hmRr : (m : ℝ) + ((κ / 2 : ℕ) : ℝ) = R := by exact_mod_cast hmR
  have hk2 : ((κ / 2 : ℕ) : ℝ) * 2 ≤ κ := by exact_mod_cast (by omega : κ / 2 * 2 ≤ κ)
  have hm34 : 3 / 4 * (R : ℝ) ≤ m := by linarith
  have hmη : (m : ℝ) ≤ η * n' := le_trans hmR' hC3b
  have hmn' : (m : ℝ) < n' := by
    have := mul_le_mul_of_nonneg_right hη4 hn'pos.le
    linarith
  have hmn : m < n' := by exact_mod_cast hmn'
  have hn'P : n' ≤ P.card := by omega
  have hρη : (m : ℝ) / n' ≤ η := by rw [div_le_iff₀ hn'pos]; exact hmη
  have hρ4 : (m : ℝ) / n' ≤ 1 / 4 := le_trans hρη hη4
  have h4m : 4 * m ≤ n' := by
    have : (4 * m : ℝ) ≤ n' := by
      have := (div_le_iff₀ hn'pos).1 hρ4
      linarith
    exact_mod_cast this
  -- D
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hYκ : Y ≤ Y ^ κ := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ κ := pow_le_pow_right₀ hY1.le hκ1
  have hD1 : Y ≤ D := by
    rw [hDeq]
    calc Y = 1 * Y := (one_mul Y).symm
      _ ≤ (M : ℝ) * Y := mul_le_mul_of_nonneg_right hMR hY0.le
      _ ≤ (M : ℝ) * Y ^ κ := mul_le_mul_of_nonneg_left hYκ (by positivity)
  have hD0 : 0 < D := by linarith
  -- the hypothesis of the engine on the size
  have hhyp : 10 ^ 4 * C₁ * (Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card := by
    linarith
  -- the set F of the prime factors of M above √Y
  set F : Finset ℕ := M.primeFactors.filter (fun q : ℕ => Real.sqrt Y < q) with hF
  have hFω : F.card ≤ ω := by
    rw [hωdef]; exact p244f_omega Y hY1 M hM1
  have hFprime : ∀ q ∈ F, q.Prime := by
    intro q hq
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at hq
    exact hq.1.1
  have hF61 : 61 * (κ : ℝ) * (F.card : ℝ) * Real.log Y ≤ Y := by
    have h1 : (F.card : ℝ) ≤ ω := by exact_mod_cast hFω
    have h2 : 61 * (κ : ℝ) * (F.card : ℝ) * Real.log Y ≤ 61 * (κ : ℝ) * ω * Real.log Y := by gcongr
    linarith
  -- the numerical hypotheses of the engine
  have hsum : η * P.card + ((P.card - n' : ℕ) : ℝ) ≤ 3 * η * n' := by
    have hsub : P.card - n' = 3 * κ + ω := by omega
    rw [hsub]
    have hs0 := Nat.cast_nonneg (α := ℝ) (3 * κ + ω)
    have hη1 : η * ((3 * κ + ω : ℕ) : ℝ) ≤ ((3 * κ + ω : ℕ) : ℝ) / 4 := by
      nlinarith only [hs0, hη4]
    have hη2 : ((3 * κ + ω : ℕ) : ℝ) ≤ η * P.card := by push_cast; linarith only [hC1]
    rw [hn'R]
    nlinarith only [hη1, hη2, hs0, hη0]
  have hT1 := p244f_numk κ (3 * κ + ω) P.card n' m (ctrlK Y η P.card) hκ1 hm1 hn'add h4m
    (by
      have h1 : 4 * ((3 * κ + ω : ℕ) : ℝ) * m ≤ 4 * ((3 * κ + ω : ℕ) : ℝ) * R := by gcongr
      push_cast at h1 ⊢
      linarith)
    (by
      unfold ctrlK
      have : 0 ≤ Real.log Y := hlogY.le
      positivity)
    hKb
  have hT2a := p244f_c4 κ m R η D hη0 hη4 hD0 hm1 hmR hR2κ
    hC4
  have hT2 := p244d_numt κ m n' η D hη0 hη4 hn'1
    (by
      have : (m : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ hm0.le hmR' 2
      linarith)
    hD0.le hT2a
  have hPprime : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y := hP
  obtain ⟨qs, hinj, hqprops, Hprob⟩ := Heng Y hX0 P hPprime D η hD1 hη0 (by linarith) hhyp κ hκ1
    hC2b F hFprime hF61 n' m hm1 hmn hn'P hρη hρ4 hsum
    (by simpa [ctrlK] using hT1) hT2
  have hqprime : ∀ j, (qs j).Prime := fun j => (hqprops j).1
  have hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y := fun j =>
    ⟨(hqprops j).2.1, (hqprops j).2.2.1⟩
  have hqF : ∀ j, qs j ∉ F := fun j => (hqprops j).2.2.2
  have hqM : ∀ j, ¬ qs j ∣ M := by
    intro j hdvd
    apply hqF j
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hqprime j, hdvd, by omega⟩, by linarith [(hq j).1]⟩
  have hPM : (P.filter fun p => p ∣ M).card ≤ ω := by
    refine le_trans (Finset.card_le_card ?_) hFω
    intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨(hPprime p hp.1).1, hp.2, by omega⟩, (hPprime p hp.1).2.1⟩
  obtain ⟨P', hP'sub, hP'card, hqP', hL'1, hL'D, hcopP, hcopQ⟩ :=
    p244f_combin Y hY16 P hPprime M hM1 hMd κ qs hqprime hq hqM ω n' hPM (by omega)
  have hL'D' : (ctrlLprime M qs : ℝ) ≤ D := by rw [hDeq]; exact hL'D
  refine ⟨qs, hinj, fun j => ⟨hqprime j, (hq j).1, (hq j).2, hqM j⟩, P', hP'sub, hqP', hP'card,
    hL'D', hcopP, hcopQ, ?_⟩
  intro g hg
  have hprob := Hprob (ctrlLprime M qs) hL'1 hL'D' P' hP'sub hP'card hqP'
    (fun p hp => (hcopP p hp).1) (fun j => (hcopQ j).1) g hg
  have hρ0 : (0 : ℝ) < (m : ℝ) / n' := div_pos hm0 hn'pos
  have hρ1 : (m : ℝ) / n' ≤ 1 := by linarith
  have hcount := ABCarmichaelOmega.p212e_count P' qs ((m : ℝ) / n') hρ0 hρ1 (ctrlLprime M qs) g
    (m + κ / 2) (by omega) _ hprob
  rw [hmR] at hcount
  have hcard : ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin κ)).powerset).filter
      (fun BK : Finset ℕ × Finset (Fin κ) =>
        ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod (ctrlLprime M qs)) =
          (g : ZMod (ctrlLprime M qs)) ∧ BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) =
      (ctrlPairCount P' qs (ctrlLprime M qs) g R : ℝ) := by
    unfold ctrlPairCount
    congr 2
    ext BI
    simp only [Finset.mem_filter]
    tauto
  rw [hcard] at hcount
  refine le_trans ?_ hcount
  unfold ctrlBound
  rw [← hn'def, ← hκdef, ← hDdef]
  -- the arithmetic
  have hφ : (0 : ℝ) < (Nat.totient (ctrlLprime M qs) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hL'1
  have hφD : (Nat.totient (ctrlLprime M qs) : ℝ) ≤ D := by
    have : (Nat.totient (ctrlLprime M qs) : ℝ) ≤ (ctrlLprime M qs : ℝ) := by exact_mod_cast Nat.totient_le _
    linarith
  have hκ0 : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hsR : Real.sqrt m ≤ Real.sqrt R := Real.sqrt_le_sqrt hmR'
  have hR0 : (0 : ℝ) < R := by linarith
  have e1 : ((n' : ℝ) / R) ^ (R - κ) ≤ (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_div]
    exact div_le_div_of_nonneg_left hn'pos.le hm0 hmR'
  have e2 : 1 / (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤
      1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h5 : (Nat.totient (ctrlLprime M qs) : ℝ) * Real.sqrt m ≤ D * Real.sqrt R :=
      mul_le_mul hφD hsR hsm.le hD0.le
    calc 10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m
        = 10 * ((κ : ℝ) + 1) * ((Nat.totient (ctrlLprime M qs) : ℝ) * Real.sqrt m) := by ring
      _ ≤ 10 * ((κ : ℝ) + 1) * (D * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 10 * D * ((κ : ℝ) + 1) * Real.sqrt R := by ring
  have e3 : (1 : ℝ) ≤ 2 ^ κ := one_le_pow₀ (by norm_num)
  have hA' : 0 ≤ (((m : ℝ) / n')⁻¹) ^ (R - κ) := by positivity
  have hB' : 0 ≤ 1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m) := by
    positivity
  rw [div_eq_mul_one_div]
  have h1 := mul_le_mul e1 e2 (by positivity) hA'
  have h2 : (((m : ℝ) / n')⁻¹) ^ (R - κ) *
        (1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m)) ≤
      1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m) * 2 ^ κ *
        (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
    have h6 : (((m : ℝ) / n')⁻¹) ^ (R - κ) *
        (1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m)) * 1 ≤
        (((m : ℝ) / n')⁻¹) ^ (R - κ) *
        (1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m)) * 2 ^ κ :=
      mul_le_mul_of_nonneg_left e3 (mul_nonneg hA' hB')
    calc _ = (((m : ℝ) / n')⁻¹) ^ (R - κ) *
        (1 / (10 * (Nat.totient (ctrlLprime M qs) : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m)) * 1 := by ring
      _ ≤ _ := h6
      _ = _ := by ring
  exact h1.trans h2
