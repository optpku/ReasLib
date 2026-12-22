/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Affine

/-!
# Affine objects of a category fibred in groupoids

The full subcategory `𝒳_affine` of objects of a category fibred in groupoids
over `(Sch/S)_fppf` that lie over affine schemes, equipped with the chaotic
topology and the universe-lifted commutative structure sheaf obtained by
restricting global sections along the projection.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

/-- The full subcategory `𝒳_affine` of objects lying over affine schemes. -/
abbrev affineSite := (affineObjects X).FullSubcategory

/-- The restricted projection `𝒳_affine ⥤ Sch/S`. -/
abbrev affineToOver : affineSite X ⥤ Over S :=
  affineInclusion X ⋙ X.p

/-- The projection from affine objects to affine schemes over the base. -/
def affineSiteToAffineOver : affineSite X ⥤ S.AffineOver where
  obj x := Scheme.AffineOver.mk (X.p.obj x.obj).left x.property (X.p.obj x.obj).hom
  map f := Scheme.AffineOver.homMk (X.p.map f.hom).left (Over.w (X.p.map f.hom))
  map_id x := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply InducedCategory.hom_ext
    exact congrArg (fun f ↦ f.left) (X.p.map_id x.obj)
  map_comp f g := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply InducedCategory.hom_ext
    exact congrArg (fun f ↦ f.left) (X.p.map_comp f.hom g.hom)

/-- The affine projection sends an object to its underlying affine scheme over the base. -/
theorem affineSiteToAffineOver_obj (x : affineSite X) :
    (affineSiteToAffineOver X).obj x =
      Scheme.AffineOver.mk (X.p.obj x.obj).left x.property (X.p.obj x.obj).hom := rfl

/-- The affine projection sends a morphism to its underlying scheme morphism. -/
theorem affineSiteToAffineOver_map {x y : affineSite X} (f : x ⟶ y) :
    (Scheme.AffineOver.toScheme S).map ((affineSiteToAffineOver X).map f) =
      (X.p.map f.hom).left := rfl

end AlgebraicGeometry.GroupoidsOver
