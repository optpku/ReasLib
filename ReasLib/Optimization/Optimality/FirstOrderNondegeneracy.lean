/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr

/-!
# First-order nondegeneracy

For a real Hilbert space objective, `firstOrderNondegeneracyCoefficient` is the
inner product of the gradient and the displacement from a reference point, divided
by the product of their norms. First-order nondegeneracy requires a global minimizer,
differentiability away from it, and a uniform positive lower bound on this coefficient.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Section 4.2.
-/

@[expose] public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The cosine-type coefficient comparing the gradient at `x` with the displacement `x - xStar`
from the reference point `xStar` to `x`. In a Hilbert space, the dual norm of the gradient is
identified with the ordinary norm. -/
def firstOrderNondegeneracyCoefficient
    (f : E → ℝ) (xStar x : E) : ℝ :=
  inner ℝ (∇ f x) (x - xStar) / (‖∇ f x‖ * ‖x - xStar‖)

/-- The first-order nondegeneracy coefficient is the inner product of the gradient and
displacement divided by the product of their norms. -/
theorem firstOrderNondegeneracyCoefficient_def
    (f : E → ℝ) (xStar x : E) :
    firstOrderNondegeneracyCoefficient f xStar x =
      inner ℝ (∇ f x) (x - xStar) / (‖∇ f x‖ * ‖x - xStar‖) :=
  rfl

/-- A scalar `τ` is a first-order nondegeneracy lower bound for `f` at `xStar` when it is
positive and is a uniform lower bound for the normalized gradient/displacement coefficient away from the
reference point. -/
def IsFirstOrderNondegeneracyLowerBound
    (f : E → ℝ) (xStar : E) (τ : ℝ) : Prop :=
  0 < τ ∧
    ∀ ⦃x : E⦄, x ≠ xStar →
      τ ≤ firstOrderNondegeneracyCoefficient f xStar x

namespace IsFirstOrderNondegeneracyLowerBound

variable {f : E → ℝ} {xStar : E} {τ : ℝ}

/-- Every first-order nondegeneracy lower bound is positive. -/
theorem pos (hτ : IsFirstOrderNondegeneracyLowerBound f xStar τ) : 0 < τ :=
  hτ.1

/-- An admissible first-order nondegeneracy threshold is at most the coefficient at each
point distinct from the reference point. -/
theorem le_coefficient
    (hτ : IsFirstOrderNondegeneracyLowerBound f xStar τ) {x : E} (hx : x ≠ xStar) :
    τ ≤ firstOrderNondegeneracyCoefficient f xStar x :=
  hτ.2 hx

end IsFirstOrderNondegeneracyLowerBound

/-- An unconstrained objective `f` is first-order nondegenerate at `xStar` if `xStar` is a
global minimizer, `f` is differentiable at every `x ≠ xStar`, and the normalized inner
product of `∇ f x` with `x - xStar` has a uniform positive lower bound over those points. -/
class IsFirstOrderNondegenerate
    (f : E → ℝ) (xStar : E) : Prop where
  /-- The reference point `xStar` is a global minimizer of `f`. -/
  isMinOn : IsMinOn f Set.univ xStar
  /-- Away from the optimizer, `f` is differentiable, hence its canonical gradient is well-defined
  in the first-order sense. -/
  differentiableAt {x : E} (_hx : x ≠ xStar) : DifferentiableAt ℝ f x
  /-- The cosine coefficient has a uniform positive lower bound away from the optimizer. -/
  lowerBound :
    ∃ τ : ℝ, IsFirstOrderNondegeneracyLowerBound f xStar τ

/-- A first-order nondegeneracy hypothesis canonically supplies the global-minimizer fact for the
chosen optimizer `xStar`. -/
instance IsFirstOrderNondegenerate.factIsMinOn
    {f : E → ℝ} {xStar : E} [hf : IsFirstOrderNondegenerate f xStar] :
    Fact (IsMinOn f Set.univ xStar) where
  out := hf.isMinOn

namespace IsFirstOrderNondegenerate

variable {f : E → ℝ} {xStar : E}

/-- Away from the optimizer, the canonical gradient vector `∇ f x` is the actual gradient of
`f` at `x`. -/
theorem hasGradientAt
    (hf : IsFirstOrderNondegenerate f xStar) {x : E} (hx : x ≠ xStar) :
    HasGradientAt f (∇ f x) x :=
  (hf.differentiableAt hx).hasGradientAt

end IsFirstOrderNondegenerate
