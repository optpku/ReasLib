/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SelfFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.EtaleLocalRing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing

/-!
# Local-ring dimensions of smooth self 2-fibre products

For a smooth scheme morphism to a locally Noetherian algebraic stack, the
local-ring dimension of the self 2-fibre product is the sum of the source
local-ring dimension and the fibre local-ring dimension at the diagonal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
