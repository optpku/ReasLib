/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.StructureSheafPresentation

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology

/-!
# Small étale comparison of a representing algebraic space

A bicategorical equivalence `e : F.toGroupoids ≌ X` induces a functor
`u : F_étale ⥤ X` by sending an étale morphism `φ : U ⟶ F` to `e.hom` applied
to the corresponding object of `S_F`.  Continuity and cocontinuity of `u` give
the morphism of ringed sites `π_F` and the morphism of ringed topoi `i_F`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The Yoneda component of an étale morphism `U ⟶ F`, as a section of the functor of
points of `F` over `U`. -/
def yonedaSection {F : AlgebraicSpace S} {U : Over S} (φ : AlgebraicSpace.ofOver U ⟶ F) :
    F.functorOfPoints.obj (op U) :=
  yonedaEquiv (φ : yoneda.obj U ⟶ F.functorOfPoints)

/-- `yonedaSection φ` is the Yoneda evaluation of `φ`. -/
theorem yonedaSection_eq {F : AlgebraicSpace S} {U : Over S}
    (φ : AlgebraicSpace.ofOver U ⟶ F) :
    yonedaSection φ = yonedaEquiv (φ : yoneda.obj U ⟶ F.functorOfPoints) :=
  rfl

variable (F : AlgebraicSpace S) (X : GroupoidsOver S) 

variable [smallEtaleSheafify : HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]

variable [(AlgebraicSpace.smallEtaleTopology F).HasSheafCompose (forget RingCat.{u})]
variable [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]

variable [HasWeakSheafify X.etaleTopology (Type u)]

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type (u + 1))]

variable [HasWeakSheafify X.etaleTopology (Type (u + 1))]

end AlgebraicGeometry.GroupoidsOver
