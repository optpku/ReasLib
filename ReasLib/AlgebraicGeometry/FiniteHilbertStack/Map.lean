/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Restriction

/-!
# The 1-morphism of finite Hilbert stacks induced by a morphism of sources

A 1-morphism `G : X' ⟶ X` of categories fibred in groupoids induces
`H_d(X'/Y) ⟶ H_d(X/Y)` by applying the fibre functor of `G` to the `X`-component
of a quintuple and composing the comparison isomorphism with `fiberFunctor.comp`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}
variable {X' X Y : GroupoidsOver S}

end AlgebraicGeometry.FiniteHilbertStack
