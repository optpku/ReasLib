/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory

/-!
# Characteristic functors of morphisms of schemes

The set-valued functor sending `T / S` to a point if `T ⟶ S` factors through a
fixed morphism `S' ⟶ S`, and to empty otherwise, together with the associated
category fibred in groupoids.
-/

@[expose] public section

open CategoryTheory Opposite TypeCat
open AlgebraicGeometry
open FiberedCategoryOver

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Factorization

/-- The characteristic functor of factoring through `f : S' ⟶ S`: it sends `T` to a
point if `T ⟶ S` factors through `f`, and to empty otherwise. -/
def factorsThroughFunctor {S S' : Scheme.{u}} (f : S' ⟶ S) :
    (Over S)ᵒᵖ ⥤ Type u where
  obj T := ULift.{u} (PLift (Nonempty (T.unop ⟶ Over.mk f)))
  map {X Y} α := TypeCat.ofHom fun x ↦
    ULift.up.{u, 0} (PLift.up (x.down.down.map fun g ↦ α.unop ≫ g))
  map_id _ := by
    ext x
    exact Subsingleton.elim _ _
  map_comp _ _ := by
    ext x
    exact Subsingleton.elim _ _

end AlgebraicGeometry.GroupoidsOver.Factorization
