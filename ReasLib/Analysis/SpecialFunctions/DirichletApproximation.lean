/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Dirichlet
public import ReasLib.Analysis.SpecialFunctions.Thomae
public import Mathlib
public import ReasLib.Analysis.OneVariable.Darboux

/-!
# Approximating the Dirichlet function by denominator bounds

The `n`th indicator is one at rationals whose reduced denominator is
at most `n` and zero elsewhere. It has finite support on `[0, 1]`,
where it is Riemann integrable with integral zero. The indicators
converge pointwise on the real line to the indicator of the rationals,
the Dirichlet function.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 6, Section 6.2.
-/

@[expose] public section


section

open Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace Real

/-- The denominator indicator is one at rationals with reduced denominator at most `n` and zero at all other real points. -/
def denominatorIndicatorSeq (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n then 1 else 0

/-- Each denominator indicator is Darboux Riemann integrable over the unit interval with integral zero. -/
lemma riemannIntegral_denominatorIndicatorSeq (n : ℕ) :
    ∃ hf : RiemannIntegrableOn (denominatorIndicatorSeq n) 0 1,
      riemannIntegral (denominatorIndicatorSeq n) 0 1 hf = 0 := by
  classical
  let S : Set ℝ :=
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n}
  have hfin : S.Finite := by
    simpa [S] using Real.finite_Icc_zero_one_rat_den_le n
  obtain ⟨hf0, hI0⟩ :=
    constant_function_riemannIntegral (c := 0) (a := 0) (b := 1) (by norm_num)
  have hI0' : riemannIntegral (fun _ : ℝ => (0 : ℝ)) 0 1 hf0 = 0 := by
    simpa using hI0
  have hfg :
      ∀ x ∈ Set.Icc (0 : ℝ) 1 \ S,
        denominatorIndicatorSeq n x = (fun _ : ℝ => 0) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := hx.1
    have hxnot : x ∉ S := hx.2
    have hxnot' :
        ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧
          ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n) := by
      simpa [S] using hxnot
    have hnot : ¬ ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n := by
      intro hq
      exact hxnot' ⟨hxIcc, hq⟩
    simp [denominatorIndicatorSeq, hnot]
  obtain ⟨hf, hI⟩ :=
    _root_.riemannIntegral_congr_off_finite (a := 0) (b := 1)
      (f := fun _ : ℝ => 0) (g := denominatorIndicatorSeq n) (S := S) hf0 hfin hfg
  refine ⟨hf, ?_⟩
  simpa [hI0'] using hI

/-- The denominator indicators converge pointwise on the real line to the Dirichlet function. -/
lemma tendsto_denominatorIndicatorSeq_dirichlet (x : ℝ) :
    Tendsto (fun n : ℕ => denominatorIndicatorSeq n x) atTop (𝓝 (dirichlet x)) := by
  classical
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · have hrat' := hrat
    rcases hrat with ⟨q, hq⟩
    have h_eventually :
        ∀ᶠ n in atTop, denominatorIndicatorSeq n x = 1 := by
      refine (eventually_atTop.2 ?_)
      refine ⟨q.den, ?_⟩
      intro n hn
      have hq' : ∃ q' : ℚ, (q' : ℝ) = x ∧ q'.den ≤ n := by
        exact ⟨q, hq, hn⟩
      simp [denominatorIndicatorSeq, hq']
    refine (tendsto_congr' h_eventually).2 ?_
    rw [dirichlet_value_rational hrat']
    exact tendsto_const_nhds
  · have h_eventually :
        ∀ᶠ n in atTop, denominatorIndicatorSeq n x = 0 := by
      refine Filter.Eventually.of_forall ?_
      intro n
      have hnot : ¬ ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n := by
        intro hq
        rcases hq with ⟨q, hq⟩
        exact hrat ⟨q, hq.1⟩
      simp [denominatorIndicatorSeq, hnot]
    refine (tendsto_congr' h_eventually).2 ?_
    rw [dirichlet_value_irrational hrat]
    exact tendsto_const_nhds

end Real

end

end
