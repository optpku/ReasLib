/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.GlobalConvergence
public import ReasLib.Optimization.DFP.WolfeCounterexample.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# Failure of global weak-Wolfe convergence for DFP

A two-dimensional inverse-form DFP counterexample refutes global convergence
under the weak Wolfe conditions with coefficients `1 / 4` and `3 / 4`. Since
this pair is admissible, the same example refutes the universal claim over all
admissible weak Wolfe coefficients.
-/

public section

namespace DFP

/-- Global convergence of inverse-form DFP under weak Wolfe fails at
coefficients `(1 / 4, 3 / 4)`. -/
theorem not_globalWeakWolfeConvergenceAt_fixedParameters :
    ¬ GlobalWeakWolfeConvergenceAt (1 / 4 : ℝ) (3 / 4 : ℝ) := by
  have hdimension : 2 ≤ (2 : ℕ) := by
    norm_num
  obtain ⟨counterexample⟩ := existsWeakWolfeCounterexample 2 hdimension
  have hlower : (0 : ℝ) < 1 / 2 := by
    norm_num
  have hupper : (1 / 2 : ℝ) ≤ 3 / 2 := by
    norm_num
  exact not_globalWeakWolfeConvergenceAt_of_counterexample
    counterexample hdimension hlower hupper

/-- The weak-Wolfe counterexample at coefficients `(1 / 4, 3 / 4)` refutes
global convergence of inverse-form DFP over all admissible Wolfe coefficients. -/
theorem not_universalGlobalWeakWolfeConvergence_fixedParameters :
    ¬ UniversalGlobalWeakWolfeConvergence := by
  have hdimension : 2 ≤ (2 : ℕ) := by
    norm_num
  obtain ⟨counterexample⟩ := existsWeakWolfeCounterexample 2 hdimension
  have hlower : (0 : ℝ) < 1 / 2 := by
    norm_num
  have hupper : (1 / 2 : ℝ) ≤ 3 / 2 := by
    norm_num
  have hc₁ : (0 : ℝ) < 1 / 4 := by
    norm_num
  have hc₁₂ : (1 / 4 : ℝ) < 3 / 4 := by
    norm_num
  have hc₂ : (3 / 4 : ℝ) < 1 := by
    norm_num
  exact not_universalGlobalWeakWolfeConvergence_of_counterexample
    counterexample hdimension hlower hupper hc₁ hc₁₂ hc₂

end DFP
