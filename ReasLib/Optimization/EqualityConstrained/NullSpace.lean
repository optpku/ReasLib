/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Null-space gradient coordinates

For a matrix `Z` of tangent directions and an ambient gradient `g`, the
reduced gradient is `Zᵀ g`. The search direction maps the negative reduced
gradient back to the ambient space by multiplying by `Z`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 11.4.
-/

@[expose] public section

noncomputable section

namespace EqualityConstrained.NullSpace

variable {ambientDim tangentDim : ℕ}

/-- The reduced gradient `Zᵀ g` in the coordinates supplied by the columns of `Z`. -/
def reducedGradient
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim)) : EuclideanSpace ℝ (Fin tangentDim) :=
  Matrix.toEuclideanLin (Z.transpose) g

/-- Unfolding `reducedGradient Z g` gives `Zᵀ g`. -/
theorem reducedGradient_eq
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim)) :
    reducedGradient Z g =
      Matrix.toEuclideanLin (Z.transpose) g :=
  rfl

/-- The projected-gradient search direction `d = -Z ḡ`. -/
def direction
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (gBar : EuclideanSpace ℝ (Fin tangentDim)) : EuclideanSpace ℝ (Fin ambientDim) :=
  -Matrix.toEuclideanLin Z gBar

/-- Unfolding `direction Z gBar` gives `-Z ḡ`. -/
theorem direction_eq
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (gBar : EuclideanSpace ℝ (Fin tangentDim)) :
    direction Z gBar =
      -Matrix.toEuclideanLin Z gBar :=
  rfl

end EqualityConstrained.NullSpace
