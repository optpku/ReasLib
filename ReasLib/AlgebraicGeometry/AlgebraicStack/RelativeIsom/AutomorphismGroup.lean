/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Base
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Group
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Evaluation

/-!
# Automorphism group algebraic spaces of sections

For a morphism `x : U.toGroupoids ⟶ X` from an algebraic space into an algebraic
stack, the sheaf `Isom_X(x, x)` is represented by a group algebraic space
`autGroup x` over `U`.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Limits Bicategory MonoidalCategory CartesianMonoidalCategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeIsom

variable {S : Scheme.{u}} {X : GroupoidsOver S} 
variable {U : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicStack.RelativeIsom
