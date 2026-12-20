/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosSemidefCone

/-!
# Diagonal semidefinite relaxation

For a real symmetric matrix `A`, a diagonal majorant is specified by a vector
`y` whose slack matrix `diagonal y - A` is positive semidefinite. This cone
constraint is equivalent to `A ≤ diagonal y` in the Loewner order. The
relaxation value is the infimum of the coordinate sum of `y` over all such
majorants.
-/

open Matrix
open scoped BigOperators MatrixOrder RealSymmetricMatrixSpace

noncomputable section

namespace DiagonalSemidefiniteRelaxation

variable {n : ℕ}

/-- The feasible set of diagonal majorants of a real symmetric matrix `A` consists of the
vectors `y` whose slack matrix `D(y) - A` lies in the positive semidefinite cone. -/
@[expose] public def feasibleSet
    (A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y |
    ((⟨Matrix.diagonal (fun i : Fin n ↦ y i),
        RealSymmetricMatrixSpace.mem_iff_isSymm.mpr (Matrix.isSymm_diagonal _)⟩ :
        selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) - A) ∈ 𝕊^n₊}

/-- A vector `y` is feasible exactly when its diagonal matrix majorizes `A` in the Loewner
order. This order compares the matrices by positive semidefiniteness of their slack. -/
public theorem mem_feasibleSet_iff
    {A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ feasibleSet A ↔ (A : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.diagonal (fun i : Fin n ↦ y i) := by
  rw [feasibleSet, Set.mem_ofPred_eq, mem_positiveSemidefiniteCone_iff]
  change (Matrix.diagonal (fun i : Fin n ↦ y i) - (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔ _
  exact Matrix.le_iff.symm

/-- For a real symmetric matrix `A`, the diagonal semidefinite relaxation value `ψ⋆` is the
real infimum of `⟨\bar e_n, y⟩ = ∑ i, y i` over vectors `y` for which `D(y) ⪰ A`. -/
@[expose] public def optimalValue
    (A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i) '' feasibleSet A)

/-- The diagonal semidefinite relaxation value is the infimum of the coordinate-sum image of
the feasible diagonal-majorant set. -/
public theorem optimalValue_eq_sInf
    (A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    optimalValue A =
      sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i) '' feasibleSet A) :=
  rfl

end DiagonalSemidefiniteRelaxation
