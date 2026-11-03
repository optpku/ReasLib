/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-!
# Representations of self 2-fibre products

An algebraic-space representation of a self 2-fibre product identifies both
projections and the diagonal with the canonical bicategorical morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsSelfFibreProduct

end IsSelfFibreProduct

end AlgebraicGeometry.AlgebraicStack
