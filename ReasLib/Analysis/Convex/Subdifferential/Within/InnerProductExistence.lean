/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module

public import ReasLib.Analysis.Convex.Subdifferential.Within.Existence
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct

import Mathlib.Analysis.Convex.Continuous
/-!
# Existence of vector subgradients within a set

Riesz representation turns a continuous linear support of a convex function
into a vector subgradient at any interior point where the function is
continuous in a real Hilbert space. In finite dimensions, a real-valued
convex function on the whole space is continuous, so its vector
subdifferential is nonempty everywhere.
-/

@[expose] public section

section

open Set InnerProductSpace
/-- A convex function continuous at an interior point of its domain has a vector subgradient
there, obtained from a continuous-dual support by the Riesz correspondence. -/
theorem ConvexOn.innerProductSubdifferentialWithinAt_nonempty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {x : E} (hf : ConvexOn ℝ s f)
    (hc : ContinuousAt f x) (hx : x ∈ interior s) :
    (innerProductSubdifferentialWithinAt f s x).Nonempty := by
  obtain ⟨p,hp⟩ := hf.subdifferentialWithinAt_nonempty hc hx
  refine ⟨(toDual ℝ E).symm p, ?_⟩
  change toDualMap ℝ E ((toDual ℝ E).symm p) ∈ subdifferentialWithinAt f s x
  rw [← toDual_apply_eq_toDualMap_apply, (toDual ℝ E).apply_symm_apply]
  exact hp

/-- A real-valued convex function on the whole of a finite-dimensional real inner product space
has a vector subgradient at every point. -/
theorem ConvexOn.innerProductSubdifferentialAt_nonempty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x : E) :
    (innerProductSubdifferentialAt f x).Nonempty := by
  have hcontinuous : ContinuousOn f univ := by
    simpa only [interior_univ] using hf.continuousOn_interior
  have hc : ContinuousAt f x := (continuousOn_univ.mp hcontinuous).continuousAt
  rw [← innerProductSubdifferentialWithinAt_univ]
  exact hf.innerProductSubdifferentialWithinAt_nonempty hc (by simp)
