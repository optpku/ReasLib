/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Groupoid
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeSquare
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.DottedArrow

/-!
# Valuative squares of the relative diagonal

A valuative 2-square of `Hom.diagonal f` unpacks to an associated valuative
square of `f` together with two dotted arrows `(a₁, α₁, id)` and
`(a₂, α₂, φ)`. Isomorphism classes of dotted arrows of the original square
are identified with morphisms between those two dotted arrows.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace AlgebraicGeometry.AlgebraicStack.ValuativeCommSq

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

variable {f : X ⟶ Y}

end AlgebraicGeometry.AlgebraicStack.ValuativeCommSq
