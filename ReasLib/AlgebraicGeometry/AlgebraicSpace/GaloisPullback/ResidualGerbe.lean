/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GaloisPullback.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypePoints
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism

/-!
# A non-Noetherian one-point algebraic space and its residual gerbe

The fppf quotient `X = U / G` of the Galois pullback
`U = Spec AlgebraicNumbers.algebraicQ ×_{Spec ℚ} Spec AlgebraicNumbers.algebraicQ` is a reduced algebraic space
with a unique point, and is not locally Noetherian. The composite
`x : Spec AlgebraicNumbers.algebraicQ ⟶ U ⟶ X` is a locally finite type monomorphism which is
the residual gerbe at that unique point, but is not an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.GaloisPullback
open AlgebraicGeometry.AlgebraicStack
open FiberedCategoryOver.Groupoids (toFunctor toBasedFunctor)
open scoped Bicategory

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.GaloisPullback

end AlgebraicGeometry.AlgebraicSpace.GaloisPullback
