/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Cover.Small
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous
public import ReasLib.CategoryTheory.Category.ULift

/-!
# Small affine Zariski and étale sites

This module packages the small affine Zariski and étale sites of a scheme behind a uniform
selector, together with their topologies and canonical inclusions into the corresponding full
small sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.SmallStandardTopology.Affine

/-- The category underlying the selected small affine site of `S`. -/
def site (τ : SmallStandardTopology) (S : Scheme.{u}) : Cat.{u, u + 1} :=
  match τ with
  | .zariski => Cat.objULift.{u, u, u + 1} S.smallAffineZariskiSite
  | .etale => Cat.of S.AffineEtale

/-- The inclusion of the selected affine site into the corresponding full small site. -/
def inclusion (τ : SmallStandardTopology) (S : Scheme.{u}) :
    site τ S ⥤ τ.site S :=
  match τ with
  | .zariski =>
      Cat.ObjULift.down.{u, u, u + 1} S.smallAffineZariskiSite ⋙
        Scheme.smallAffineZariskiInclusion S
  | .etale => Scheme.AffineEtale.Spec S

/-- The canonical functor from the selected affine site to schemes over `S`. -/
def toOver (τ : SmallStandardTopology) (S : Scheme.{u}) : site τ S ⥤ Over S :=
  inclusion τ S ⋙ τ.toOver S

end AlgebraicGeometry.SmallStandardTopology.Affine
