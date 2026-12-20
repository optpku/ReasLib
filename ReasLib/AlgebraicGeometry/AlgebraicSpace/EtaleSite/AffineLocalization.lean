/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Affine étale localization

Postcomposition along an étale morphism acts on affine étale sites. For an
étale morphism from an affine scheme, this identifies its affine étale site
with the slice site over the corresponding affine chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Postcomposition with an étale morphism `f : X ⟶ Y` sends affine schemes étale over `X`
to affine schemes étale over `Y`. -/
def affineEtaleRestriction {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f] :
    affineEtaleSite X ⥤ affineEtaleSite Y where
  obj U :=
    { obj := (etaleRestriction f).obj U.obj
      property := U.property }
  map g := ObjectProperty.homMk ((etaleRestriction f).map g.hom)
  map_id U := ObjectProperty.hom_ext _ ((etaleRestriction f).map_id U.obj)
  map_comp g h := ObjectProperty.hom_ext _ ((etaleRestriction f).map_comp g.hom h.hom)

/-- The object map of `affineEtaleRestriction f` is `etaleRestriction f` on the underlying
small étale object. -/
@[simp]
theorem affineEtaleRestriction_obj {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (U : affineEtaleSite X) :
    ((affineEtaleRestriction f).obj U).obj = (etaleRestriction f).obj U.obj :=
  rfl

/-- The morphism map of `affineEtaleRestriction f` is `etaleRestriction f` on the underlying
small étale morphism. -/
@[simp]
theorem affineEtaleRestriction_map {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    {U V : affineEtaleSite X} (g : U ⟶ V) :
    ((affineEtaleRestriction f).map g).hom = (etaleRestriction f).map g.hom :=
  rfl

/-- Postcomposition on affine étale sites preserves the underlying scheme over `S`. -/
@[simp]
theorem affineEtaleRestriction_obj_left {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (U : affineEtaleSite X) :
    ((affineEtaleRestriction f).obj U).obj.left = U.obj.left :=
  rfl

variable {Y : AlgebraicSpace S} {U : Over S} [IsAffine U.left]

/-- The morphism in `Y_{affine,étale}` from the postcomposition of `V` with `f` to `f` itself. -/
def affineEtaleLocalizationHom (f : ofOver U ⟶ Y) [Etale f]
    (V : affineEtaleSite (ofOver U)) :
    (affineEtaleRestriction f).obj V ⟶ affineEtaleSite.mk f :=
  ObjectProperty.homMk (MorphismProperty.CostructuredArrow.homMk
    (Yoneda.fullyFaithful.preimage (V.obj.hom : yoneda.obj V.obj.left ⟶ yoneda.obj U))
    trivial (congrArg
      (fun g : yoneda.obj V.obj.left ⟶ yoneda.obj U ↦
        g ≫ (f : yoneda.obj U ⟶ Y.functorOfPoints))
      (Yoneda.fullyFaithful.map_preimage
        (V.obj.hom : yoneda.obj V.obj.left ⟶ yoneda.obj U))))

/-- The underlying morphism of schemes over `S` of `affineEtaleLocalizationHom` is
the canonical Yoneda preimage of its structure morphism. -/
@[simp]
theorem affineEtaleLocalizationHom_left (f : ofOver U ⟶ Y) [Etale f]
    (V : affineEtaleSite (ofOver U)) :
    (affineEtaleLocalizationHom f V).hom.left =
      Yoneda.fullyFaithful.preimage (V.obj.hom : yoneda.obj V.obj.left ⟶ yoneda.obj U) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
