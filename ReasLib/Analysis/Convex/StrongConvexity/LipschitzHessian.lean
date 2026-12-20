/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import Mathlib.Analysis.Convex.Strong

/-!
# Strongly convex objectives with Lipschitz Hessians

`ConvexAnalysis.IsStrongConvexC3Objective` packages three-times continuous
differentiability, whole-space strong convexity with positive modulus
`σ₂`, and a global Hessian Lipschitz constant `L₃`. The module relates this
class to the objective-class notation and gives the corresponding bound
on the operator norm of the difference of two Hessians.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 5.
-/

public section

universe u

namespace ConvexAnalysis

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued objective on a real normed space lies in the strongly convex `C³`
regime with parameters `σ₂` and `L₃` when `σ₂ > 0`, the objective is `σ₂`-strongly
convex on the whole space, its Hessian is globally `L₃`-Lipschitz in the sense of
`C22[L₃]`, and it is three-times continuously differentiable. -/
class IsStrongConvexC3Objective
    (σ2 : ℝ) (L3 : NNReal) (f : E → ℝ) : Prop
    extends HasLipschitzContinuousHessian L3 f where
  /-- The strong-convexity parameter `σ₂` is positive. -/
  sigma_pos : 0 < σ2
  /-- The objective is `σ₂`-strongly convex on the whole space. -/
  strongConvex : StrongConvexOn Set.univ σ2 f
  /-- The objective is three-times continuously differentiable. -/
  contDiffThree : ContDiff ℝ 3 f

end ConvexAnalysis

/-- The set of strongly convex `C³` objectives with modulus `σ₂` and Hessian Lipschitz bound
`L₃`. -/
scoped[StrongConvexC22] notation "𝓢[" σ2 ", " L3 "]²²" =>
  setOf (ConvexAnalysis.IsStrongConvexC3Objective σ2 L3)

namespace ConvexAnalysis.IsStrongConvexC3Objective

open scoped StrongConvexC22 Gradient

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in `𝓢[σ₂, L₃]²²` is equivalent to the strongly convex `C³` objective predicate
at the same parameters. -/
theorem mem_iff {σ2 : ℝ} {L3 : NNReal} {f : E → ℝ} :
    f ∈ Set.ofPred (IsStrongConvexC3Objective σ2 L3) ↔ IsStrongConvexC3Objective σ2 L3 f :=
  Iff.rfl

/-- An objective in `𝓢[σ₂, L₃]²²` belongs to the Hessian-Lipschitz class `C22[L₃]`. -/
theorem mem_C22 {σ2 : ℝ} {L3 : NNReal} {f : E → ℝ}
    (hf : f ∈ Set.ofPred (IsStrongConvexC3Objective σ2 L3)) :
    f ∈ Set.ofPred (HasLipschitzContinuousHessian L3) :=
  hf.toHasLipschitzContinuousHessian

/-- On a real Hilbert space, an objective in `𝓢[σ₂, L₃]²²` satisfies the Hessian
operator-norm estimate `‖∇² f(x) - ∇² f(y)‖ ≤ L₃ ‖x - y‖`. -/
theorem hessian_norm_sub_le
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {σ2 : ℝ} {L3 : NNReal} {f : X → ℝ}
    (hf : f ∈ Set.ofPred (IsStrongConvexC3Objective σ2 L3)) (x y : X) :
    ‖hessian f x - hessian f y‖ ≤ (L3 : ℝ) * ‖x - y‖ :=
  HasLipschitzContinuousHessian.norm_sub_le (mem_C22 hf) x y

end ConvexAnalysis.IsStrongConvexC3Objective
