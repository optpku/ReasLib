/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe

/-!
# Morphisms inducing isomorphisms of residual gerbes

A morphism induces an isomorphism of residual gerbes at specified points when
it sends one point to the other and admits a commuting equivalence between
residual-gerbe inclusions at those points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace inducesIsoOnResidualGerbes

end inducesIsoOnResidualGerbes

end AlgebraicGeometry.AlgebraicStack
