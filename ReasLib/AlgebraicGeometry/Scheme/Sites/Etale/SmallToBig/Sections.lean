/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Adjunction.Whiskering

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

variable {S T : Scheme.{u}}

/-- The pullback projection maps relocalized base changes to their original objects. -/
private def pullbackRelocalizationToIdentity (f : T ⟶ S) :
    smallEtalePullback f ⋙ relocalizationFunctor f ⟶ relocalizationFunctor (𝟙 S) :=
  (Functor.associator (smallEtalePullback f)
    (MorphismProperty.Over.forget @Etale ⊤ T) (Over.map f)).inv ≫
    whiskerRight (MorphismProperty.Over.pullbackCompForgetIso
      (P := @Etale) (Q := ⊤) f).hom (Over.map f) ≫
    (Functor.associator (MorphismProperty.Over.forget @Etale ⊤ S)
      (Over.pullback f) (Over.map f)).hom ≫
    whiskerLeft (MorphismProperty.Over.forget @Etale ⊤ S)
      (Over.mapPullbackAdj f).counit ≫
    whiskerLeft (MorphismProperty.Over.forget @Etale ⊤ S) (Over.mapId S).inv

end AlgebraicGeometry.Scheme.Etale.SmallToBig
