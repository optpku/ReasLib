/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReasLib.Topology.Order.Epigraph

/-!
# Epigraph of the real exponential

The epigraph of the real exponential consists of pairs whose height is at least the
exponential of the base coordinate. Its interior consists exactly of the pairs with
strict inequality.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Section 5.4.
-/

public section

namespace ConvexAnalysis

/-- The closed epigraph of the real exponential function consists of pairs `(x, t)`
with `Real.exp x ≤ t`. -/
@[expose] def expEpigraph : Set (ℝ × ℝ) :=
  constrainedEpigraph (Set.univ : Set ℝ) (fun x : ℝ ↦ (Real.exp x : WithTop ℝ))

/-- A pair lies in the exponential epigraph exactly when its second coordinate is at
least the exponential of its first coordinate. -/
theorem mem_expEpigraph_iff {x t : ℝ} :
    (x, t) ∈ expEpigraph ↔ t ≥ Real.exp x := by
  simp [expEpigraph]

/-- A pair lies in the interior of the exponential epigraph exactly when its second
coordinate is strictly greater than the exponential of its first coordinate. -/
theorem mem_interior_expEpigraph_iff {x t : ℝ} :
    (x, t) ∈ interior expEpigraph ↔ t > Real.exp x := by
  have hepigraph :
      expEpigraph = {p : ℝ × ℝ | p.1 ∈ (Set.univ : Set ℝ) ∧ Real.exp p.1 ≤ p.2} := by
    ext ⟨y, r⟩
    simpa using (mem_expEpigraph_iff (x := y) (t := r))
  rw [hepigraph]
  constructor
  · intro h
    exact (interior_epigraph_subset_strict_epigraph (s := Set.univ) (f := Real.exp) h).2
  · intro h
    exact mem_interior_epigraph_of_continuousAt
      (s := Set.univ) Real.continuous_exp.continuousAt (by simp) h

end ConvexAnalysis
