/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.MayerVietoris
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace EtaleRelativeMayerVietoris

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- The site-level comparison
`smallEtalePullback (W.ι ≫ f) ⋙ etaleRestriction W.ι ⟶ smallEtalePullback f`. -/
noncomputable def siteToAlong (f : X ⟶ Y) (W : X.Opens) :
    Scheme.smallEtalePullback (W.ι ≫ f) ⋙ Scheme.etaleRestriction W.ι ⟶
      Scheme.smallEtalePullback f :=
  MorphismProperty.Over.pullbackMapHomPullback (T := Scheme.{u})
    (P := @AlgebraicGeometry.Etale.{u}) (Q := (⊤ : MorphismProperty Scheme.{u}))
    W.ι (inferInstance : Etale W.ι) (MorphismProperty.top_apply W.ι) f

/-- The small-etale site object over `X` obtained by pulling `W ⟶ Y` back along
an étale morphism `T ⟶ Y`. -/
noncomputable abbrev pulledSite (f : X ⟶ Y) (W : X.Opens) : Y.Etale ⥤ X.Etale :=
  Scheme.smallEtalePullback (W.ι ≫ f) ⋙ Scheme.etaleRestriction W.ι

end EtaleRelativeMayerVietoris
