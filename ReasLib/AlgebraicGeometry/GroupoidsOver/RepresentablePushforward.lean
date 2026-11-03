/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.RepresentingFunctor

/-!
# Continuity of the representing functor of a representable 1-morphism

A representable 1-morphism of categories fibred in groupoids over
`(Sch/S)_fppf` has a representing functor `u : Y_τ ⥤ X_τ` which is
continuous, defines a morphism of sites `X_τ → Y_τ`, and induces the same
morphism of topoi as `f` itself. Pushforward along `f` evaluates as
`F(u(y))`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits Opposite
open FiberedCategoryOver.Groupoids AlgebraicGeometry.GroupoidsOver
open FiberedCategoryOver.Groupoids.representingFunctor
  (structureMap adjunction pushforwardComparison)
open Functor.LeftAdjoint Functor.ContinuousRightAdjoint
open scoped Bicategory

universe u w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable (f : X ⟶ Y)  (τ : StandardTopology)

section morphismOfTopoiIn

variable [HasSheafify (X.associatedTopology τ) (Type (max (u + 1) w))]

end morphismOfTopoiIn

variable [∀ P : X.totalᵒᵖ ⥤ Type w, HasRightKanExtension (toFunctor f).op P]

end AlgebraicGeometry.GroupoidsOver
