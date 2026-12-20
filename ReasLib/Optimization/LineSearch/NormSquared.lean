/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Squared-norm tests for subgradient line search

The sufficient-descent test requires a drop proportional to the step
length times the squared norm of the search direction. The conjugate
subgradient acceptance test bounds the directional pairing at
the trial point below by a negative multiple of that squared norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

/-- The sufficient-descent test requires `f y ≤ f x - m₂ * α * ‖d‖ ^ 2`. -/
def SatisfiesSufficientDescentStep
    {E : Type*} [Norm E]
    (f : E → ℝ) (x y d : E) (α m₂ : ℝ) : Prop :=
  f y ≤ f x - m₂ * α * ‖d‖ ^ 2

/-- The sufficient-descent test bounds the trial value by the current value
minus `m₂ * α * ‖d‖ ^ 2`. -/
theorem satisfiesSufficientDescentStep_iff
    {E : Type*} [Norm E]
    (f : E → ℝ) (x y d : E) (α m₂ : ℝ) :
    SatisfiesSufficientDescentStep f x y d α m₂ ↔
      f y ≤ f x - m₂ * α * ‖d‖ ^ 2 :=
  Iff.rfl

/-- The endpoint acceptance test bounds `inner ℝ g d` below by `-(m₁ * ‖d‖ ^ 2)`. -/
def SatisfiesConjugateSubgradientAcceptanceTest
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g d : E) (m₁ : ℝ) : Prop :=
  inner ℝ g d ≥ -(m₁ * ‖d‖ ^ 2)

/-- The endpoint acceptance test is equivalent to the squared-norm lower bound
on the inner product of the trial subgradient and the search direction. -/
theorem satisfiesConjugateSubgradientAcceptanceTest_iff
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g d : E) (m₁ : ℝ) :
    SatisfiesConjugateSubgradientAcceptanceTest g d m₁ ↔
      inner ℝ g d ≥ -(m₁ * ‖d‖ ^ 2) :=
  Iff.rfl
