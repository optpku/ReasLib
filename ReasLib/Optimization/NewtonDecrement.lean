module

public import ReasLib.Analysis.Convex.Hessian.Operator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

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
