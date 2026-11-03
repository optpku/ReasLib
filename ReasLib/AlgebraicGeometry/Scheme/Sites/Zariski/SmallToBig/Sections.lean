/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.SmallToBig
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Adjunction.Whiskering

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Zariski.SmallToBig

variable {S T : Scheme.{u}}

/-- The pullback projection maps relocalized base changes to their original objects. -/
private def pullbackRelocalizationToIdentity (f : T ⟶ S) :
    smallZariskiPullback f ⋙ relocalizationFunctor f ⟶ relocalizationFunctor (𝟙 S) :=
  (Functor.associator (smallZariskiPullback f)
    (MorphismProperty.Over.forget @IsOpenImmersion ⊤ T) (Over.map f)).inv ≫
    whiskerRight (MorphismProperty.Over.pullbackCompForgetIso
      (P := @IsOpenImmersion) (Q := ⊤) f).hom (Over.map f) ≫
    (Functor.associator (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S)
      (Over.pullback f) (Over.map f)).hom ≫
    whiskerLeft (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S)
      (Over.mapPullbackAdj f).counit ≫
    whiskerLeft (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S) (Over.mapId S).inv

end AlgebraicGeometry.Scheme.Zariski.SmallToBig
