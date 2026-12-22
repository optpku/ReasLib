/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Basic
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-!
# Small étale and big ph comparison

The comparison from the big ph topos to the small étale topos, its canonical
inverse-image square, and the right mate for pushforward along scheme morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PhComparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Site-level identification of the two paths around the small-étale / big-ph square. -/
private noncomputable def smallPhRelocalizationSiteIso :
    smallEtalePullback f ⋙ relocalizationFunctor (𝟙 X) ≅
      relocalizationFunctor (𝟙 Y) ⋙ Over.pullback f :=
  let forget (Z : Scheme.{u}) := Scheme.Etale.forget Z
  Iso.symm <|
    Functor.associator (forget Y) (Over.map (𝟙 Y)) (Over.pullback f) ≪≫
      Functor.isoWhiskerLeft (forget Y)
        (Functor.isoWhiskerRight (Over.mapId Y) (Over.pullback f) ≪≫
          Functor.leftUnitor (Over.pullback f)) ≪≫
      (show forget Y ⋙ Over.pullback f ≅ smallEtalePullback f ⋙ forget X from
        Iso.refl _) ≪≫
      Functor.isoWhiskerLeft (smallEtalePullback f)
        ((Functor.rightUnitor (forget X)).symm ≪≫
          Functor.isoWhiskerLeft (forget X) (Over.mapId X).symm)

section TypeSheaves

variable [HasSheafify X.smallEtaleTopology (Type (u + 1))]
variable [HasSheafify Y.smallEtaleTopology (Type (u + 1))]

end TypeSheaves

end AlgebraicGeometry.Scheme.PhComparison

end

end
