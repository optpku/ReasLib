/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize

/-!
# Functoriality of small groupoid quotient stacks

A morphism of algebraic-space groupoids acts on small functor-of-points groupoids.
The induced functor on their co-Grothendieck constructions extends through stackification.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver.Groupoids
open Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}

/-- The image of a functor-of-points arrow has the images of its original endpoints. -/
private theorem presheafMap_endpoints (f : Hom G H) (T : (Over S)ᵒᵖ)
    {x y : G.U.left.functorOfPoints.obj T} (p : G.FunctorPointHom x y) :
    H.s.left.app T (f.arrow.left.app T p.arrow) = f.obj.left.app T x ∧
      H.t.left.app T (f.arrow.left.app T p.arrow) = f.obj.left.app T y := by
  constructor
  · show H.s.left.app T (f.arrow.left.app T p.arrow) = f.obj.left.app T x
    have h := congrArg (fun k : G.R ⟶ H.U ↦ k.left.app T p.arrow) f.map_s
    change f.obj.left.app T (G.s.left.app T p.arrow) =
      H.s.left.app T (f.arrow.left.app T p.arrow) at h
    exact h.symm.trans (congrArg (f.obj.left.app T) p.source)
  · show H.t.left.app T (f.arrow.left.app T p.arrow) = f.obj.left.app T y
    have h := congrArg (fun k : G.R ⟶ H.U ↦ k.left.app T p.arrow) f.map_t
    change f.obj.left.app T (G.t.left.app T p.arrow) =
      H.t.left.app T (f.arrow.left.app T p.arrow) at h
    exact h.symm.trans (congrArg (f.obj.left.app T) p.target)

/-- The arrow map on functor-of-points is the arrow component of the groupoid morphism. -/
private def presheafMapArrow (f : Hom G H) (T : (Over S)ᵒᵖ)
    {x y : G.U.left.functorOfPoints.obj T} (p : G.FunctorPointHom x y) :
    H.FunctorPointHom (f.obj.left.app T x) (f.obj.left.app T y) :=
  FunctorPointHom.ofArrow (f.arrow.left.app T p.arrow)
    (presheafMap_endpoints f T p).1 (presheafMap_endpoints f T p).2

/-- Endpoint transport preserves equality of point arrows with equal underlying sections. -/
private theorem functorPointHom_hext {T : Over S}
    {x y x' y' : H.U.left.functorOfPoints.obj (op T)}
    (p : H.FunctorPointHom x y) (q : H.FunctorPointHom x' y')
    (hx : x = x') (hy : y = y') (hp : p.arrow = q.arrow) : HEq p q := by
  cases hx
  cases hy
  cases p
  cases q
  cases hp
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
