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
  let forget (X : Scheme.{u}) := Scheme.Etale.forget X
  (Functor.associator (smallEtalePullback f) (forget T) (Over.map f)).inv ≫
    whiskerRight
      (show smallEtalePullback f ⋙ forget T ≅ forget S ⋙ Over.pullback f from
        Iso.refl _).hom (Over.map f) ≫
    (Functor.associator (forget S) (Over.pullback f) (Over.map f)).hom ≫
    whiskerLeft (forget S) (Over.mapPullbackAdj f).counit ≫
    whiskerLeft (forget S) (Over.mapId S).inv

end AlgebraicGeometry.Scheme.Etale.SmallToBig
