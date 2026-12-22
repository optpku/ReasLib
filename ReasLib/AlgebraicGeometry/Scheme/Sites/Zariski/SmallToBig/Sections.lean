/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Pullback projections from the small Zariski site

For a scheme morphism $f : T \to S$, an open subscheme $U$ of $S$ pulls back to
$U \times_S T$. After viewing the pullback as a scheme over $S$, the projection
to $U$ is natural in the open subscheme. This module constructs that natural
transformation using the counit of the adjunction between postcomposition and
pullback in the slice categories.
-/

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
