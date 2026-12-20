/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature

/-!
# Sufficient decrease along a quadratic trial arc

At a trial parameter `α = γ ^ i`, the arc adds a linear displacement
`α • s` and a quadratic displacement `α² • d` to the base point.
The sufficient-decrease test compares the objective change with a scaled
model using the gradient pairing in direction `s` and the Hessian
quadratic form in direction `d`, weighted by `α` and `α⁴ / 2`,
respectively. The first accepted index is the least one passing the test.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

noncomputable section

open scoped Gradient InnerProduct

namespace NegativeCurvatureArc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic trial arc from `x` has linear direction `s` and quadratic direction `d`. -/
@[expose]
def trialPoint (x s d : E) (α : ℝ) : E :=
  x + α • s + (α ^ (2 : ℕ)) • d

/-- Evaluating the trial arc at `α` adds `α • s` and `α² • d` to the base point. -/
theorem trialPoint_apply (x s d : E) (α : ℝ) :
    trialPoint x s d α = x + α • s + (α ^ (2 : ℕ)) • d :=
  rfl

variable [CompleteSpace E]

/-- The trial at `γ ^ i` passes the sufficient-decrease test when its objective change is
at most `ρ` times the sum of the scaled gradient pairing and Hessian quadratic term. -/
@[expose]
def Accepts (f : E → ℝ) (x s d : E) (γ ρ : ℝ) (i : ℕ) : Prop :=
  f (trialPoint x s d (γ ^ i)) - f x ≤
    ρ * ((γ ^ i) * inner ℝ s (gradient f x) +
      (1 / 2 : ℝ) * (γ ^ (4 * i)) * hessianQuadraticAt f x d)

/-- The sufficient-decrease test compares the objective change on the quadratic arc with
the gradient pairing in direction `s` and the Hessian quadratic value in direction `d`. -/
theorem accepts_iff (f : E → ℝ) (x s d : E) (γ ρ : ℝ) (i : ℕ) :
    Accepts f x s d γ ρ i ↔
      f (trialPoint x s d (γ ^ i)) - f x ≤
        ρ * ((γ ^ i) * inner ℝ s (gradient f x) +
          (1 / 2 : ℝ) * (γ ^ (4 * i)) * hessianQuadraticAt f x d) :=
  Iff.rfl

/-- The first accepted index `m` passes the sufficient-decrease test, and every
natural index smaller than `m` fails it. -/
@[expose]
def IsFirstAcceptedIndex (f : E → ℝ) (x s d : E) (γ ρ : ℝ) (m : ℕ) : Prop :=
  Accepts f x s d γ ρ m ∧
    ∀ j : ℕ, j < m → ¬ Accepts f x s d γ ρ j

/-- The first accepted index is the least element of the set of acceptable trial indices. -/
theorem isFirstAcceptedIndex_iff_isLeast (f : E → ℝ) (x s d : E) (γ ρ : ℝ) (m : ℕ) :
    IsFirstAcceptedIndex f x s d γ ρ m ↔ IsLeast {i : ℕ | Accepts f x s d γ ρ i} m :=
  minimal_iff_forall_lt.symm.trans
    (minimal_iff_isLeast (s := {i : ℕ | Accepts f x s d γ ρ i}))

end NegativeCurvatureArc
