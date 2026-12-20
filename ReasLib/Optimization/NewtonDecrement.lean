/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Hessian.Operator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# The Newton decrement

The Newton decrement is the square root of the inverse-Hessian quadratic form
on the gradient of a real-valued function on a real Hilbert space. The definition
uses the totalized inverse of the Hessian operator. The scoped notation
`λ[f; x | hx]` expresses the same quantity at a point of a domain with a
positive-definite Hessian.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 5.
-/

public section

noncomputable section

namespace ConvexAnalysis

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Newton decrement of `f` at `x` is the square root of the inverse-Hessian quadratic
form evaluated on the gradient, using the totalized continuous linear inverse. -/
abbrev newtonDecrement (f : E → ℝ) (x : E) : ℝ :=
  Real.sqrt (inner ℝ (∇ f x) ((hessian f x).inverse (∇ f x)))

namespace NewtonDecrement

/-- The Newton decrement of `f` at a point `x` of a domain where its Hessian is positive
definite. -/
abbrev ofPosDefMem (f : E → ℝ) (x : E) {dom : Set E}
    [HasPositiveDefiniteHessianOn dom f] (_hx : x ∈ dom) : ℝ :=
  newtonDecrement f x

/-- Notation for the Newton decrement at a feasible point of a positive-definite Hessian domain. -/
scoped notation:max "λ[" f "; " x " | " hx "]" =>
  ofPosDefMem f x hx

/-- At a feasible point of a positive-definite Hessian domain, the Newton decrement is the
square root of the inverse-Hessian gradient pairing. -/
theorem ofPosDefMem_def (f : E → ℝ) (x : E) {dom : Set E}
    [HasPositiveDefiniteHessianOn dom f] (hx : x ∈ dom) :
    λ[f; x | hx] = Real.sqrt (inner ℝ (∇ f x) ((hessian f x).inverse (∇ f x))) :=
  rfl

end NewtonDecrement

end ConvexAnalysis
