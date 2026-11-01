/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Zaiwen Wen
-/
module

public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Unconstrained optimality for differentiable convex functions -/
public section
open Set

/-- A differentiable point of a convex function is an unconstrained minimum
exactly when its canonical derivative vanishes. Differentiability is pointwise;
no continuity of the derivative is required. -/
theorem ConvexOn.isMinOn_univ_iff_fderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hc : ConvexOn ℝ univ f) (hd : DifferentiableAt ℝ f x) :
    IsMinOn f univ x ↔ fderiv ℝ f x = 0 := by
  constructor
  · intro hmin
    exact (hmin.isLocalMin (by simp)).fderiv_eq_zero
  · intro hzero y _
    have h := hc.firstOrder_of_hasFDerivAt hd.hasFDerivAt (mem_univ x) (mem_univ y)
    simpa [hzero] using h
