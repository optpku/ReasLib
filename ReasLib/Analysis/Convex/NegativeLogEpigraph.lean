/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ReasLib.Topology.Order.Epigraph

/-!
# The epigraph of the negative logarithm

On the positive real half-line, the epigraph of `x ↦ -Real.log x` consists
of pairs with `0 < x` and `-Real.log x ≤ t`. Its interior is obtained by
making the height inequality strict.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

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

/-- A point `(x, t)` lies in the interior of the epigraph of the negative logarithm
restricted to the positive ray exactly when `0 < x` and `-Real.log x < t`. -/
public theorem mem_interior_constrainedEpigraph_negLog_iff {x t : ℝ} :
    (x, t) ∈ interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
      (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ))) ↔
      0 < x ∧ -Real.log x < t := by
  have hepigraph :
      constrainedEpigraph (Set.Ioi (0 : ℝ))
        (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ)) =
        {p : ℝ × ℝ | p.1 ∈ Set.Ioi (0 : ℝ) ∧ -Real.log p.1 ≤ p.2} := by
    ext ⟨y, r⟩
    exact mem_constrainedEpigraph_negLog_iff
  rw [hepigraph]
  constructor
  · intro hp
    exact interior_epigraph_subset_strict_epigraph
      (s := Set.Ioi (0 : ℝ)) (f := fun y ↦ -Real.log y) hp
  · rintro ⟨hx, ht⟩
    exact mem_interior_epigraph_of_continuousAt
      (f := fun y ↦ -Real.log y) (Real.continuousAt_log hx.ne').neg
      (by rwa [isOpen_Ioi.interior_eq]) ht
