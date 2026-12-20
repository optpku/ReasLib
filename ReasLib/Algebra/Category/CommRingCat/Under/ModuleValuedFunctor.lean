/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Module-valued functors on commutative algebras

A module-valued functor assigns a `B`-module to every commutative `A`-algebra `B`.
A map of algebras induces a semilinear transition map, expressed as a linear map
into the target module with scalars restricted along the algebra map.
Morphisms of these functors are families of linear maps that commute with the
transitions.
-/

@[expose] public section

open CategoryTheory

universe u v

/-- A functor on `A`-algebras whose value at `B` is a `B`-module and whose map along
`f : B ⟶ B'` is `B`-linear after restriction of scalars along `f`. -/
structure ModuleValuedFunctor (A : CommRingCat.{u}) where
  /-- The module assigned to an `A`-algebra. -/
  obj (B : Under A) : ModuleCat.{v} B.right
  /-- The semilinear transition map, expressed as a linear map into restriction of scalars. -/
  map {B B' : Under A} (f : B ⟶ B') :
    obj B ⟶ (ModuleCat.restrictScalars f.right.hom).obj (obj B')
  /-- Transition along an identity morphism is the identity on elements. -/
  map_id (B : Under A) (x : obj B) : map (𝟙 B) x = x
  /-- Transition along a composite is the composite of the transition maps. -/
  map_comp {B B' B'' : Under A} (f : B ⟶ B') (g : B' ⟶ B'') (x : obj B) :
    map (f ≫ g) x = map g (map f x)

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

/-- A morphism of module-valued functors, with a linear component over every algebra. -/
structure Hom (F G : ModuleValuedFunctor.{u, v} A) where
  /-- The component over the algebra `B`. -/
  app (B : Under A) : F.obj B ⟶ G.obj B
  /-- The components commute with transition maps. -/
  naturality {B B' : Under A} (f : B ⟶ B') (x : F.obj B) :
    G.map f (app B x) = app B' (F.map f x)

end ModuleValuedFunctor
