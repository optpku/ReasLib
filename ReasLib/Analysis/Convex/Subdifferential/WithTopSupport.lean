/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import ReasLib.Analysis.InnerProductSpace.OrientedHyperplane
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Supporting hyperplanes from subgradients

A nonzero subgradient at `x₀` of a function valued in `WithTop ℝ` is normal
to a supporting hyperplane of the sublevel set at height `f x₀`. The
hyperplane passes through `x₀`, and the affine minorant inequality places
the entire sublevel set in its closed lower half-space.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

public section

open scoped WithTopConvexAnalysis

universe u

namespace WithTopConvexAnalysis

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonzero subgradient `g` at `x0` defines a supporting affine hyperplane of the sublevel
set `{x | f x ≤ f x0}`, with normal `g` and offset `inner ℝ g x0`. The set lies in
the closed lower half-space, and the hyperplane meets it at `x0`. -/
theorem isSupporting_sublevelSet
    {f : E → WithTop ℝ} {x0 g : E} (hg : g ∈ ∂ f(x0)) (hg0 : g ≠ 0) :
    (AffineHyperplane.mk g hg0 (inner ℝ g x0)).IsSupporting {x : E | f x ≤ f x0} := by
  constructor
  · intro x hx
    apply AffineHyperplane.mem_closedLowerHalfspace_iff.mpr
    change inner ℝ g x ≤ inner ℝ g x0
    simpa only [inner_sub_right, sub_nonpos] using inner_sub_nonpos_of_mem_subdifferential hg hx
  · refine ⟨x0, ?_, ?_⟩
    · change f x0 ≤ f x0
      exact le_rfl
    · exact AffineHyperplane.mem_carrier_iff.mpr rfl

/-- For a nonzero subgradient `g` at `x0`, the coordinate hyperplane with normal `g` and
offset `inner ℝ g x0` supports the sublevel set `{x | f x ≤ f x0}`. -/
theorem isSupportingHyperplane_sublevelSet
    {f : E → WithTop ℝ} {x0 g : E} (hg : g ∈ ∂ f(x0)) (hg0 : g ≠ 0) :
    IsSupportingHyperplane {x : E | f x ≤ f x0} g (inner ℝ g x0) :=
  (AffineHyperplane.isSupportingHyperplane_iff
    (H := AffineHyperplane.mk g hg0 (inner ℝ g x0))).mpr (isSupporting_sublevelSet hg hg0)

end WithTopConvexAnalysis
