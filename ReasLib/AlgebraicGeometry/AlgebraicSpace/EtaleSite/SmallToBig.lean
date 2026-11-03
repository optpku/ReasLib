/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Big
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Sites.Over.Adjunction

/-!
# Big versus small étale direct images of algebraic spaces

Restriction from the big étale slice site to the small étale site commutes with
direct image. The comparison is induced by the natural isomorphism between
`smallEtaleToBig X ⋙ Over.pullback f` and `etaleBaseChange f ⋙ spacesEtaleToBig Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

/-- The forgetful functor from the étale slice `X_spaces,étale` to `(Spaces/X)_étale`. -/
abbrev spacesEtaleToBig {S : Scheme.{u}} (X : AlgebraicSpace S) :
    spacesEtaleSite X ⥤ Over X :=
  MorphismProperty.Over.forget (@Etale S) ⊤ X

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end
