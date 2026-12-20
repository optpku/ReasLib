/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Small functor-of-points groupoids

Functor-of-points elements and arrows form groupoids with small object and Hom types.
Restriction along morphisms of schemes makes these groupoids into a presheaf.
-/

@[expose] public section

-- Exposed constructions use private endpoint and functor laws in their proof fields.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits Opposite AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A morphism between two `T`-valued functor-of-points of a groupoid in algebraic spaces. -/
structure FunctorPointHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S}
    (x y : G.U.left.functorOfPoints.obj (op T)) where
  /-- The underlying `T`-valued arrow of `R`. -/
  arrow : G.R.left.functorOfPoints.obj (op T)
  /-- The arrow has source `x`. -/
  source : G.s.left.app (op T) arrow = x
  /-- The arrow has target `y`. -/
  target : G.t.left.app (op T) arrow = y

namespace FunctorPointHom

/-- Construct a morphism of functor-of-points from an arrow with specified endpoints. -/
def ofArrow {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : G.U.left.functorOfPoints.obj (op T)}
    (arrow : G.R.left.functorOfPoints.obj (op T))
    (source : G.s.left.app (op T) arrow = x)
    (target : G.t.left.app (op T) arrow = y) :
    G.FunctorPointHom x y :=
  ⟨arrow, source, target⟩

/-- The Yoneda morphism `ofOver T ⟶ G.R.left` associated to a functor-of-points arrow. -/
def toHom {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : G.U.left.functorOfPoints.obj (op T)}
    (f : G.FunctorPointHom x y) : ofOver T ⟶ G.R.left :=
  yonedaEquiv.symm f.arrow

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}

end FunctorPointHom

end AlgebraicGeometry.GroupoidAlgebraicSpace
