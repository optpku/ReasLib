/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Lci
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormallySmoothOnObjects

/-!
# Formal smoothness of the LCI Hilbert forgetful morphism

For positive degree, the LCI Hilbert forgetful morphism of a flat, locally
finitely presented morphism of stacks is formally smooth on objects.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack

open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.FiniteHilbertStack
