/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced.ClosedImmersion

/-!
# Reduced induced structures and reduction

The reduced object property on a closed point-set is the intersection of the
essential images of all reduced closed immersions with that range on points.
Its restricted category gives the reduced induced stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids (toFunctor)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

namespace Substack

end Substack

namespace ClosedSubstackStructure

end ClosedSubstackStructure

end AlgebraicGeometry.AlgebraicStack
