/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Sites.Over.Adjunction

/-!
# Small-étale to big-fppf pushforward comparisons

Canonical inverse-image squares and right mates identifying small étale direct
images with big fppf direct images after the composite comparison
`a_S = π_S ∘ ε_S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Site-level identification of the two paths around the small-étale / big-fppf square. -/
noncomputable def fppfSmallRelocalizationSiteIso :
    smallEtalePullback f ⋙ relocalizationFunctor (𝟙 X) ≅
      relocalizationFunctor (𝟙 Y) ⋙ Over.pullback f :=
  let forget (S : Scheme.{u}) := Scheme.Etale.forget S
  (Functor.associator (smallEtalePullback f) (forget X) (Over.map (𝟙 X))).symm ≪≫
    Functor.isoWhiskerRight
      (show smallEtalePullback f ⋙ forget X ≅ forget Y ⋙ Over.pullback f from
        Iso.refl _)
      (Over.map (𝟙 X)) ≪≫
    Functor.associator (forget Y) (Over.pullback f) (Over.map (𝟙 X)) ≪≫
    Functor.isoWhiskerLeft (forget Y)
      (Functor.isoWhiskerLeft (Over.pullback f) (Over.mapId X) ≪≫
        Functor.rightUnitor (Over.pullback f)) ≪≫
    Functor.isoWhiskerLeft (forget Y)
      ((Functor.leftUnitor (Over.pullback f)).symm ≪≫
        Functor.isoWhiskerRight (Over.mapId Y).symm (Over.pullback f)) ≪≫
    (Functor.associator (forget Y) (Over.map (𝟙 Y)) (Over.pullback f)).symm

section TypeSheaves

variable [hX : HasSheafify X.smallEtaleTopology (Type (u + 1))]
variable [hY : HasSheafify Y.smallEtaleTopology (Type (u + 1))]

include hY

end TypeSheaves

end AlgebraicGeometry.Scheme.Etale.SmallToBig

end

end
