/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull

/-!
# Generalized Jacobians

For a map between real normed spaces, `generalizedJacobian F x` is the convex hull of
limits of Fréchet derivatives along sequences of differentiability points tending
to `x`. The limits are taken in the space of continuous linear maps. This module
provides the scoped notation `∂ F` and a membership characterization that unfolds
the defining convex hull.
-/

@[expose] public section

noncomputable section

open Filter

universe u v

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The generalized Jacobian of a map `F : X → Y` at `x` is the convex hull of the limits
of Fréchet derivatives along sequences of differentiability points converging to `x`.
The derivatives and their limits are continuous linear maps from `X` to `Y`. This includes
maps between finite-dimensional real Euclidean spaces. -/
def generalizedJacobian (F : X → Y) (x : X) : Set (X →L[ℝ] Y) :=
  convexHull ℝ
    {V : X →L[ℝ] Y | ∃ xs : ℕ → X,
        Tendsto xs atTop (nhds x) ∧
        (∀ i : ℕ, DifferentiableAt ℝ F (xs i)) ∧
        Tendsto (fun i : ℕ ↦ fderiv ℝ F (xs i)) atTop (nhds V)}

scoped[GeneralizedJacobian] prefix:100 "∂ " => generalizedJacobian

open scoped GeneralizedJacobian

/-- A continuous linear map belongs to the generalized Jacobian exactly when it belongs to
the convex hull of Fréchet-derivative limits along sequences of differentiability points
converging to the given point. -/
theorem mem_generalizedJacobian_iff (F : X → Y) (x : X) (V : X →L[ℝ] Y) :
    V ∈ (∂ F) x ↔
      V ∈ convexHull ℝ
        {A : X →L[ℝ] Y | ∃ xs : ℕ → X,
            Tendsto xs atTop (nhds x) ∧
            (∀ i : ℕ, DifferentiableAt ℝ F (xs i)) ∧
            Tendsto (fun i : ℕ ↦ fderiv ℝ F (xs i)) atTop (nhds A)} := by
  rfl
