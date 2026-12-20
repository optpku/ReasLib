/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.EuclideanPlaneHessian
public import ReasLib.Analysis.Convex.HessianLowerBound

/-!
# Strong convexity from a Hessian bound in the Euclidean plane

A twice continuously differentiable function on the Euclidean plane is
strongly convex with modulus `m` if its Hessian quadratic form is bounded
below by `m ‖v‖²` at every point and in every direction, for `m > 0`.
This specializes the Hilbert-space Hessian criterion to the plane.
-/

public section

namespace EuclideanPlane

/-- A twice continuously differentiable function on the Euclidean plane with a global
positive lower bound on its Hessian quadratic form is strongly convex on the whole plane. -/
theorem strongConvexOn_of_hessian_lower_bound
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℝ) (hf : ContDiff ℝ 2 f) (hm : 0 < m)
    (h_lower : ∀ x v : EuclideanSpace ℝ (Fin 2), m * ‖v‖ ^ 2 ≤ inner ℝ (hessian f x v) v) :
    StrongConvexOn Set.univ m f := by
  -- Apply the Hilbert-space criterion, which contains the affine-line integration argument.
  refine ContDiff.strongConvexOn_of_hessian_lower_bound f m hf ?_
  intro x v
  -- The Euclidean-plane Hessian is the Fréchet derivative of the gradient used there.
  simpa only [EuclideanPlane.hessian_def] using h_lower x v

end EuclideanPlane
