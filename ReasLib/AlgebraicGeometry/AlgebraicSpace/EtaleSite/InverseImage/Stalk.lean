/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SpacesEtalePoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos

/-!
# Stalks of inverse images on étale sites of algebraic spaces

The stalk of inverse image at a geometric point is canonically identified with the
original stalk at the image geometric point, through the comparison of scheme charts
with the spaces étale site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.GrothendieckTopology.Point

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable (xbar : GeometricPoint X)
open GeometricPoint

section

-- Local declaration justification (metaprogramming implementation): public fiber maps use
-- private over-category ascriptions and comparisons without exposing implementation API.
set_option backward.privateInPublic true

/-- `Over.map f` applied to `Over.mk xbar.hom` is the over-object of `ȳ = f ∘ x̄`. -/
private noncomputable def smallEtaleInverseImage_imageOverIso :
    (CategoryTheory.Over.map f).obj (Over.mk xbar.hom) ≅ Over.mk (xbar.hom ≫ f) :=
  Over.isoMk (Iso.refl _) (Category.id_comp _)

end

end AlgebraicGeometry.AlgebraicSpace
