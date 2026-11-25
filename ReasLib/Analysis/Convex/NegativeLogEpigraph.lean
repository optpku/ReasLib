module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-- A point `(x, t)` lies in the epigraph of the negative logarithm restricted to the
positive ray exactly when `x > 0` and `t ≥ -Real.log x`. -/
public theorem mem_constrainedEpigraph_negLog_iff {x t : ℝ} :
    (x, t) ∈ constrainedEpigraph (Set.Ioi (0 : ℝ))
      (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ)) ↔
      0 < x ∧ t ≥ -Real.log x := by
  rw [mem_constrainedEpigraph_iff]
  constructor
  · rintro ⟨hx, hxt⟩
    refine ⟨hx, ?_⟩
    exact_mod_cast hxt
  · rintro ⟨hx, hxt⟩
    refine ⟨hx, ?_⟩
    exact_mod_cast hxt
