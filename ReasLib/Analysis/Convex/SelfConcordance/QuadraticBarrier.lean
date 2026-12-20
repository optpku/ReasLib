/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance.Quadratic
public import ReasLib.Analysis.Convex.SelfConcordance.SublevelBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative logarithms of concave quadratics

For a positive bounded operator `A` on a real Hilbert space, the function
`φ(x) = α + ⟪a, x⟫ - ⟪A x, x⟫ / 2` is concave. Its positivity set is the
strict zero sublevel of the opposite quadratic-affine function. This
identification gives standard self-concordance of `-log φ` on that set
via the logarithmic sublevel construction.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The strict sublevel set at zero of the quadratic-affine objective with offset `-α`
and linear coefficient `-a` is the positivity set of
`x ↦ α + ⟪a, x⟫ - (1 / 2) ⟪A x, x⟫`. -/
theorem quadraticAffineObjective_neg_strictSublevel_eq
    (α : ℝ) (a : E) (A : E →L[ℝ] E) :
    {x : E | quadraticAffineObjective (-α) (-a) A x < 0} =
      {x : E | 0 < α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x} := by
  ext x
  change quadraticAffineObjective (-α) (-a) A x < 0 ↔
    0 < α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x
  rw [quadraticAffineObjective_apply]
  simp only [inner_neg_left]
  constructor <;> intro hx <;> linarith

/-- The level-zero logarithmic sublevel barrier of the quadratic-affine objective with
offset `-α` and linear coefficient `-a` equals the negative logarithm of
`x ↦ α + ⟪a, x⟫ - (1 / 2) ⟪A x, x⟫` as a function on the whole space. -/
theorem sublevelLogBarrier_quadraticAffineObjective_neg_eq
    (α : ℝ) (a : E) (A : E →L[ℝ] E) :
    sublevelLogBarrier (quadraticAffineObjective (-α) (-a) A) 0 =
      fun x ↦ -Real.log (α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x) := by
  funext x
  rw [sublevelLogBarrier_apply, quadraticAffineObjective_apply]
  simp only [inner_neg_left]
  congr 1
  ring_nf

namespace ConvexAnalysis

variable [CompleteSpace E]

/-- For a positive bounded linear operator `A` on a real Hilbert space, the negative
logarithm of the concave affine-quadratic potential
`φ(x) = α + ⟪a, x⟫ - (1 / 2) ⟪A x, x⟫` is standard self-concordant on `{x | 0 < φ(x)}`. -/
theorem negLog_concaveQuadratic_isStandardSelfConcordantOn
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive) :
    IsStandardSelfConcordantOn
      {x : E | 0 < α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x}
      (fun x ↦ -Real.log (α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x)) := by
  have hbase := quadraticAffineObjective_isSelfConcordantOnWith_zero (-α) (-a) A hA
  have hbarrier := hbase.sublevelLogBarrier_of_slack_bound 0 0 (by
    intro x hx hlt
    simp)
  have hstandard : IsStandardSelfConcordantOn
      {x : E | quadraticAffineObjective (-α) (-a) A x < 0}
      (sublevelLogBarrier (quadraticAffineObjective (-α) (-a) A) 0) := by
    simpa only [Set.mem_univ, true_and, add_zero, NNReal.sqrt_one] using hbarrier
  rw [quadraticAffineObjective_neg_strictSublevel_eq α a A,
    sublevelLogBarrier_quadraticAffineObjective_neg_eq α a A] at hstandard
  exact hstandard

end ConvexAnalysis
