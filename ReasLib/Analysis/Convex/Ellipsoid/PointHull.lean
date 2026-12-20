/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Analysis.Convex.Ellipsoid.Radius
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

/-!
# Convex hull of an ellipsoid and a point

The one-sided ellipsoid hull is the convex hull of a centered ellipsoid and one point.
For a positive-definite matrix `G`, the ellipsoid with shape matrix `G⁻¹` is the unit
ball of the norm induced by `G`. The support of the hull in each direction is the
maximum of the ellipsoid's support and the inner product with the added point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 7.
-/

public section

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm

variable {n : ℕ}

/-- For a positive-definite matrix `G` and a point `g`, the one-sided ellipsoid hull is the
convex hull of the affine ellipsoid of shape `G⁻¹` centered at zero and the singleton `{g}`. -/
@[expose] noncomputable def oneSidedEllipsoidHull
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (E(G.1⁻¹, 0) ∪ {g})

/-- The one-sided ellipsoid hull is the convex hull of the centered radius-one ellipsoid
of shape `G⁻¹` and the point `g`. -/
theorem oneSidedEllipsoidHull_eq_convexHull
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    oneSidedEllipsoidHull G g = convexHull ℝ (W[1](G.1⁻¹) ∪ {g}) := by
  unfold oneSidedEllipsoidHull
  rw [centeredMatrixEllipsoid_one_eq_affineEllipsoid G.1⁻¹]

/-- The one-sided ellipsoid hull is the convex hull of the closed primal `G`-unit ball
and the point `g`. -/
theorem oneSidedEllipsoidHull_eq_convexHull_primalUnitBall
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)) :
    oneSidedEllipsoidHull G g =
      convexHull ℝ ({x : EuclideanSpace ℝ (Fin n) | ‖x‖[G] ≤ 1} ∪ {g}) := by
  rw [oneSidedEllipsoidHull_eq_convexHull, centeredMatrixEllipsoid_inv_one_eq_primalUnitBall]

namespace SupportFunction

/-- In direction `x`, the primal support of the one-sided ellipsoid hull is the extended-real
maximum of the support of the centered radius-one ellipsoid of shape `G⁻¹` and the inner
product of `g` with `x`. -/
theorem primal_oneSidedEllipsoidHull_eq_max
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g x : EuclideanSpace ℝ (Fin n)) :
    support_function_primal (oneSidedEllipsoidHull G g) x =
      max (support_function_primal (W[1](G.1⁻¹)) x) (inner ℝ g x : EReal) := by
  rw [oneSidedEllipsoidHull_eq_convexHull, support_function_primal_convexHull_union_apply,
    support_function_primal_singleton]

end SupportFunction
end
