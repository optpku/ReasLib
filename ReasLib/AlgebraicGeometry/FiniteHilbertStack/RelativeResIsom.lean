/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Product
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Forgetful
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids

/-!
# Imports for relative restriction of scalars in finite Hilbert stacks

This module re-exports the finite Hilbert stack framework for forgetful morphisms
and the two-fibre-product machinery for categories fibred in groupoids. It also
re-exports groupoid-fibred Yoneda evaluation, which represents an object of a fibre
by a morphism from the corresponding slice.
-/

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
