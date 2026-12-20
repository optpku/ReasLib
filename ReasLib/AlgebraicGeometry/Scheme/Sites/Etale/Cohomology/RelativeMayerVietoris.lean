/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.MayerVietoris
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp

/-!
# Site comparison for relative étale Mayer–Vietoris

For an open `W` in `X` and a morphism `X ⟶ Y`, `pulledSite` sends an
étale `Y`-scheme `T` to the fiber product of `W` and `T` over `Y`, viewed
as étale over `X`. The natural transformation `siteToAlong` compares this
with the pullback of `T` to `X` via the map induced by the open immersion.
-/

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
