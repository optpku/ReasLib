module

public import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

@[expose] public section

namespace EqualityConstrained.NullSpace

variable {ambientDim constraintDim tangentDim : ℕ}

/-- A null-space basis matrix `Z` for `A` has range equal to `ker Aᵀ` and an injective
coordinate map `Z.mulVec`, so its columns are linearly independent. -/
def IsBasisFor
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ) : Prop :=
  IsReducedNullMatrix A Z ∧ Function.Injective Z.mulVec

/-- The null-space basis condition is equivalent to the transpose-kernel range condition
and injectivity of the coordinate map. -/
theorem isBasisFor_iff
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ) :
    IsBasisFor A Z ↔
      IsReducedNullMatrix A Z ∧ Function.Injective Z.mulVec :=
  Iff.rfl

/-- A null-space basis matrix is in particular a reduced-null-space matrix. -/
theorem IsBasisFor.isReducedNullMatrix
    {A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ}
    {Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ} (h : IsBasisFor A Z) :
    IsReducedNullMatrix A Z :=
  h.1

/-- A null-space basis matrix has injective coordinate map, so its columns are linearly
independent. -/
theorem IsBasisFor.mulVec_injective
    {A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ}
    {Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ} (h : IsBasisFor A Z) :
    Function.Injective Z.mulVec :=
  h.2

end EqualityConstrained.NullSpace
