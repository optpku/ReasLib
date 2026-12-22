/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Comparison
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Higher direct images on small étale sites
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The pushforward of sheaves along a composition of scheme morphisms is identified with
the pushforward along the composite site morphism. -/
def schemePushforwardCompIso {T U V : Scheme.{u}}
    {f : V ⟶ U} {g : U ⟶ T} {h : V ⟶ T}
    (e : smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback h) :
    @Functor.sheafPushforwardContinuous _ _ _ _ (smallEtalePullback f) AddCommGrpCat.{u} _
          U.smallEtaleTopology V.smallEtaleTopology
          (smallEtalePullback_isContinuous f) ⋙
        @Functor.sheafPushforwardContinuous _ _ _ _ (smallEtalePullback g) AddCommGrpCat.{u} _
          T.smallEtaleTopology U.smallEtaleTopology
          (smallEtalePullback_isContinuous g) ≅
      @Functor.sheafPushforwardContinuous _ _ _ _ (smallEtalePullback h) AddCommGrpCat.{u} _
        T.smallEtaleTopology V.smallEtaleTopology
        (smallEtalePullback_isContinuous h) :=
  Functor.sheafPushforwardContinuousComp' e AddCommGrpCat.{u}
    T.smallEtaleTopology U.smallEtaleTopology V.smallEtaleTopology

end AlgebraicGeometry.Scheme.Etale

end
