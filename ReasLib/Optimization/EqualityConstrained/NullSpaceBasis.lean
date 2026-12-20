/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

/-!
# Null-space bases for linearized equality constraints

`EqualityConstrained.NullSpace.IsBasisFor A Z` requires the range of `Z`
to equal `ker Aᵀ` and the coordinate map of `Z` to be injective. Thus the
columns span the feasible directions and each such direction has unique
coordinates in those columns.
-/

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
