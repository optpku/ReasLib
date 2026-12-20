/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Lower-bounded smooth objectives

This module bundles continuous differentiability, a global Lipschitz bound
on the gradient, and boundedness below for a real-valued objective on a
Hilbert space. It also defines an ε-solution relative to a starting point
as one whose objective value is at most the starting value and whose
gradient norm is at most ε.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 1.
-/

public section

open scoped Gradient

namespace ReasLib

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A lower-bounded `C^{1,1}_L` objective is C¹, has a globally `L`-Lipschitz gradient,
and has a lower bound on its range. -/
@[expose] def IsBoundedBelowSmooth (f : E → ℝ) (L : NNReal) : Prop :=
  ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f) ∧ BddBelow (Set.range f)

/-- The lower-bounded smooth objective condition is equivalent to C¹ regularity, a global
`L`-Lipschitz gradient bound, and lower boundedness of the range. -/
@[simp] theorem isBoundedBelowSmooth_iff (f : E → ℝ) (L : NNReal) :
    IsBoundedBelowSmooth f L ↔
      ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f) ∧ BddBelow (Set.range f) :=
  Iff.rfl

namespace IsBoundedBelowSmooth

variable {f : E → ℝ} {L : NNReal}

/-- A lower-bounded smooth objective is C¹. -/
theorem contDiff (h : IsBoundedBelowSmooth f L) : ContDiff ℝ 1 f :=
  h.1

/-- A lower-bounded smooth objective with modulus `L` has a globally `L`-Lipschitz gradient. -/
theorem lipschitz_gradient (h : IsBoundedBelowSmooth f L) : LipschitzWith L (∇ f) :=
  h.2.1

/-- The range of a lower-bounded smooth objective is bounded below. -/
theorem bddBelow (h : IsBoundedBelowSmooth f L) : BddBelow (Set.range f) :=
  h.2.2

/-- A lower-bounded smooth objective is differentiable at every point. -/
theorem differentiableAt (h : IsBoundedBelowSmooth f L) (x : E) : DifferentiableAt ℝ f x :=
  (contDiff h).differentiable_one x

/-- For a lower-bounded smooth objective, the totalized gradient gives the genuine gradient
at every point. -/
theorem hasGradientAt (h : IsBoundedBelowSmooth f L) (x : E) : HasGradientAt f (∇ f x) x :=
  (differentiableAt h x).hasGradientAt

end IsBoundedBelowSmooth

/-- A point `xBar` is an ε-solution for `f` relative to the starting point `x0` if
`f xBar ≤ f x0` and the norm of the totalized gradient at `xBar` is at most `ε`.
For a lower-bounded smooth objective, `IsBoundedBelowSmooth.hasGradientAt` identifies this
gradient with the genuine gradient. -/
@[expose] def IsEpsilonSolution (f : E → ℝ) (x0 : E) (ε : ℝ) (xBar : E) : Prop :=
  f xBar ≤ f x0 ∧ ‖∇ f xBar‖ ≤ ε

/-- An ε-solution has objective value at most the starting value and totalized gradient norm
at most `ε`, and these two inequalities suffice. -/
@[simp] theorem isEpsilonSolution_iff (f : E → ℝ) (x0 xBar : E) (ε : ℝ) :
    IsEpsilonSolution f x0 ε xBar ↔ f xBar ≤ f x0 ∧ ‖∇ f xBar‖ ≤ ε :=
  Iff.rfl

end ReasLib
