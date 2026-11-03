/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType

/-!
# Relative dimension of a space-to-stack morphism at a point

For a locally of finite type morphism from an algebraic space `T` to an
algebraic stack `X`, the relative dimension `dim_t(T_x)` is the dimension of
an algebraic-space model of the 2-fibre `T ×_X Spec k` at a lift of `t`. The
numeric value is the supremum of those fibre dimensions over representing
choices.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace RelativeDimensionChoice

variable {S : Scheme.{u}} {T : AlgebraicSpace S} {X : GroupoidsOver S}
variable   {t : AlgebraicSpace.Points T}

end RelativeDimensionChoice

end AlgebraicGeometry.AlgebraicStack
