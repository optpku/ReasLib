/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.Differential
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory
public import ReasLib.CategoryTheory.Fibered.Lifts

/-!
# Smoothness and the tangent differential

A morphism of deformation categories is smooth precisely when its tangent
differential is surjective and objects lift along small extensions whenever their
images lift.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor
open scoped Bicategory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F G : Type v} [Category.{w} F] [Category.{w} G]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
