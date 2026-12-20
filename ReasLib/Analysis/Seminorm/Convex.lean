/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Convex.Continuous

/-!
# Seminorms as closed convex functions

A seminorm on a finite-dimensional real normed space is convex and
continuous. Viewed as a `WithTop ℝ`-valued function, it therefore has
a closed convex epigraph.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 3.
-/

public section

universe u

namespace Seminorm

/-- On a finite-dimensional real normed space, the pointwise lift of any seminorm to
`WithTop ℝ` has a closed convex epigraph. Convexity on the whole space gives continuity
in the ambient topology. -/
theorem closedConvexFunction
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) :
    ClosedConvexFunction (fun x : E ↦ (p x : WithTop ℝ)) := by
  apply closedConvexFunction_coe_of_convexOn_continuous
  · simpa using p.convexOn
  · simpa [continuousOn_univ] using p.convexOn.continuousOn isOpen_univ

end Seminorm
