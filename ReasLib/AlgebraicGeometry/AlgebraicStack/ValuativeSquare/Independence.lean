/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeSquare
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Triangles
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps.Construction

/-!
# Independence of the outer 2-cell for dotted arrows

If the inertia morphism of the target algebraic stack is proper, the category
of dotted arrows of a valuative 2-square is independent of the choice of outer
2-cell up to noncanonical equivalence. Existence of a dotted arrow is then
equivalent to existence of two 2-commutative triangles, without requiring
those 2-cells to compose to the outer 2-cell.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCommSq

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   {f : X ⟶ Y}

end ValuativeCommSq

end AlgebraicGeometry.AlgebraicStack
