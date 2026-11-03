/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford

/-!
# Algebraic stacks with no automorphisms

For an algebraic stack over a scheme `S`, being a stack in setoids, the
canonical inertia 1-morphism being an equivalence, and being representable by
an algebraic space are equivalent. The corresponding criteria with an
additional Deligne-Mumford condition are also recorded.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
