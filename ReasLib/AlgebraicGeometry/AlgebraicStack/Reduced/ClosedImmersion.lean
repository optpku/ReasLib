/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Surjective
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Reduced closed immersions of algebraic stacks

Every closed subset of an algebraic stack has a reduced closed-substack
structure, unique as an essential-image object property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids (toFunctor toBasedFunctor)
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.Groupoids.Hom.ClosedImmersion

end AlgebraicGeometry.Groupoids.Hom.ClosedImmersion
