module

public import Mathlib.Analysis.InnerProductSpace.PiL2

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
