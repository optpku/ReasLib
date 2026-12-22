/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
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
    smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback (f ≫ g) :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g).symm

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
