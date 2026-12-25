import Mathlib
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_ExtendedRiemannHypothesis
import Theorems.Thm_ABCarmichaelOmega_count_beta0
import Theorems.Thm_CarmichaelShort_carmichael_iff_one_one
import Theorems.Thm_GRH_grh_critical_line_iff
import Theorems.Thm_OAI_NumberTheory_GRH_generalized_riemann_hypothesis

namespace ABCarmichaelOmega

/-- A trivial zero of a Dirichlet `L`-function is a non-positive integer, so it has real part `≤ 0`. -/
lemma p212g_trivial_re_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h : s ∈ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ) : s.re ≤ 0 := by
  obtain ⟨z, hz, rfl⟩ := h
  have hz0 : z ≤ 0 := by
    unfold OAI.NumberTheory.GRH.trivialZeros at hz
    split_ifs at hz with h1 h2
    · obtain ⟨n, rfl⟩ := hz; omega
    · obtain ⟨n, rfl⟩ := hz; omega
    · obtain ⟨n, rfl⟩ := hz; omega
  have : ((z : ℂ)).re = (z : ℝ) := Complex.intCast_re z
  rw [this]
  exact_mod_cast hz0

/-- GRH for Dirichlet `L`-functions, in the form of the mission, from the platform's theorem for primitive
characters. -/
lemma p212g_grh : ABCarmichael.GRHStatement := by
  unfold ABCarmichael.GRHStatement
  refine GRH.grh_critical_line_iff.mp ?_
  intro q _ χ hχ s hs0 _ hzero
  refine OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hzero ?_
  intro hmem
  have := p212g_trivial_re_nonpos χ s hmem
  linarith

end ABCarmichaelOmega

theorem solution :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ n : ℕ, IsCarmichael n ∧ n.primeFactors.card = R := by
  have h := (ABCarmichaelOmega.count_beta0 ABCarmichaelOmega.p212g_grh 1 1 one_ne_zero one_ne_zero
    (Or.inr odd_one)).2
  obtain ⟨R₀, hR⟩ := h
  refine ⟨R₀, fun R hR0 => ?_⟩
  obtain ⟨n, hn, _, hc⟩ := hR R hR0
  exact ⟨n, (CarmichaelShort.carmichael_iff_one_one n).mpr hn, hc⟩
