/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Convex.Function

/-!
# Convex functions composed with smooth maps

`ReasLib.ConvexComposite` represents a real-valued objective as the composition
of a convex outer function with a continuously differentiable inner map between
real normed spaces. Changing coordinates by continuous linear equivalences in
both spaces pulls the resulting objective back along the domain equivalence.
-/

@[expose] public section

namespace ReasLib

/-- A real-valued convex function composed with a continuously differentiable map. -/
structure ConvexComposite (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  smoothMap : E → F
  outerFunction : F → ℝ
  smoothMap_contDiff : ContDiff ℝ 1 smoothMap
  outerFunction_convex : ConvexOn ℝ Set.univ outerFunction

namespace ConvexComposite

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Evaluate the objective determined by the chosen decomposition. -/
def objective (p : ConvexComposite E F) : E → ℝ := p.outerFunction ∘ p.smoothMap

@[simp] theorem objective_apply (p : ConvexComposite E F) (x : E) :
    p.objective x = p.outerFunction (p.smoothMap x) := rfl

/-- Express the inner and outer functions in new continuous linear coordinates. -/
def changeCoordinates (p : ConvexComposite E F) (e : E ≃L[ℝ] E') (f : F ≃L[ℝ] F') :
    ConvexComposite E' F' where
  smoothMap := f ∘ p.smoothMap ∘ e.symm
  outerFunction := p.outerFunction ∘ f.symm
  smoothMap_contDiff := f.contDiff.comp (p.smoothMap_contDiff.comp e.symm.contDiff)
  outerFunction_convex := p.outerFunction_convex.comp_linearMap f.symm.toLinearEquiv.toLinearMap

/-- Changing both coordinate systems pulls the objective back along the domain equivalence. -/
theorem objective_changeCoordinates (p : ConvexComposite E F) (e : E ≃L[ℝ] E')
    (f : F ≃L[ℝ] F') : (p.changeCoordinates e f).objective = p.objective ∘ e.symm := by
  funext x
  simp [objective, changeCoordinates]

end ConvexComposite
end ReasLib
