module

public import ReasLib.Analysis.Convex.ClosedWithTopFunction
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Convex.Continuous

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
