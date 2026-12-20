/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperSupport
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.CategoryTheory.Subobject.FactorThru

/-!
# Composition of pullback and direct image on the small étale site

`smallEtalePullbackCompIso` identifies successive base changes of étale
objects with base change along the composite scheme morphism.
`etaleAbelianPushforwardCompIso` uses this identification to compare
iterated ordinary direct image of abelian étale sheaves with direct image
along the composite. These isomorphisms provide the ordinary direct image
comparison for the compact-support setup.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Small-étale base change along `g` then `f` is naturally isomorphic to base
change along `f ≫ g`. -/
def smallEtalePullbackCompIso :
    smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback (f ≫ g) := by
  let stableAlong {A B : Scheme.{u}} (h : A ⟶ B) :
      MorphismProperty.IsStableUnderBaseChangeAlong
        (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) h := by
    constructor
    intro T U p q k sq hk
    exact @MorphismProperty.IsStableUnderBaseChange.of_isPullback Scheme.{u} _
      (@AlgebraicGeometry.Etale.{u}) AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
      A T U B h k p q sq hk
  let pullbacksAlong {A B : Scheme.{u}} (h : A ⟶ B) :
      MorphismProperty.HasPullbacksAlong
        (C := Scheme.{u}) (@AlgebraicGeometry.Etale.{u}) h := by
    constructor
    intro W k _
    exact (inferInstance : CategoryTheory.Limits.HasPullback k h)
  refine Iso.symm ?_
  exact @MorphismProperty.Over.pullbackComp Scheme.{u} _
    (@AlgebraicGeometry.Etale.{u}) ⊤ (by infer_instance) X Y Z f g
    (stableAlong f) (stableAlong g) (pullbacksAlong f) (pullbacksAlong g)
    (by infer_instance) (by infer_instance) (f ≫ g) rfl

/-- Iterated direct image of abelian small-étale sheaves is naturally isomorphic
to direct image along the composite morphism. -/
def etaleAbelianPushforwardCompIso :
    (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology Y.smallEtaleTopology ≅
      (smallEtalePullback (f ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology X.smallEtaleTopology :=
  sheafPushforwardContinuousComp' (smallEtalePullbackCompIso f g) AddCommGrpCat.{u}
    Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology

variable [IsSeparated f] [LocallyOfFiniteType f]
variable [IsSeparated g] [LocallyOfFiniteType g]

end AlgebraicGeometry.Scheme.Etale

end
