/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.EuclideanPlane
public import ReasLib.Analysis.Calculus.Gradient.OrthogonalSum.Hessian

/-!
# Hessian bounds for a planar objective with an orthogonal complement

Suppose a `C²` planar objective has Hessian matrix bounded below by half the
identity and above by three halves of the identity in the positive-semidefinite
order. Extending the objective by adding half the squared norm on any finite
orthogonal complement preserves these bounds. The extended Hessian quadratic
form is thus bounded by `(1 / 2) * ‖v‖²` and `(3 / 2) * ‖v‖²` in every direction `v`.
-/

public section

open scoped Matrix

namespace EuclideanSpace.OrthogonalSum.Gradient

/-- If a twice continuously differentiable planar objective has Hessian matrix bounds
`(1 / 2)I ≼ ∇²f ≼ (3 / 2)I` everywhere, adjoining the quadratic complement
`‖w‖ ^ 2 / 2` on any finite coordinate summand preserves these bounds on the
Hessian quadratic form. -/
theorem quadraticForm_objective_of_plane_bounds {κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ 2 f)
    (h_lower : ∀ z,
      (EuclideanPlane.hessianMatrix f z - (1 / 2 : ℝ) • 1).PosSemidef)
    (h_upper : ∀ z,
      ((3 / 2 : ℝ) • 1 - EuclideanPlane.hessianMatrix f z).PosSemidef)
    (p v : EuclideanSpace ℝ (Fin 2 ⊕ κ)) :
    let F : EuclideanSpace ℝ (Fin 2 ⊕ κ) → ℝ := objective f
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient F) p v) v ∧
      inner ℝ (fderiv ℝ (gradient F) p v) v ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  dsimp only
  have hfBounds : HasHessianBounds (1 / 2 : ℝ) (3 / 2 : ℝ) f :=
    (EuclideanPlane.hasHessianBounds_iff_hessianMatrix hf).2 fun z =>
      ⟨h_lower z, h_upper z⟩
  have hsum :=
    hasHessianBounds_objective (kappa := κ) hf hfBounds (by norm_num) (by norm_num)
  simpa only [hessian_def] using (hsum.at p).quadraticForm v

end EuclideanSpace.OrthogonalSum.Gradient
