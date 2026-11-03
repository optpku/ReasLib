/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Product
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Forgetful
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.TwoFibreProduct

namespace AlgebraicGeometry

namespace FiniteHilbertStack

variable {S : Scheme.{u}}

end FiniteHilbertStack

end AlgebraicGeometry
