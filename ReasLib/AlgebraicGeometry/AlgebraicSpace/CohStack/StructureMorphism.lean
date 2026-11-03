/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic

/-!
# Structure morphism of the stack of coherent sheaves

A finite-presentation morphism `f : X ⟶ B` of algebraic spaces determines a
1-morphism `forget f : toGroupoids f ⟶ Classifying.toGroupoids B` over
`Over S`, sending `(T, g, F)` to the functor-of-points element of `g`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupScheme Opposite
open CategoryTheory.BasedFunctor
open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped CategoryTheory.BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

section StructureFunctor

-- The exposed functor is assembled from private concrete map data and law proofs.
set_option backward.privateInPublic true

end StructureFunctor

end AlgebraicGeometry.AlgebraicSpace.CohStack
