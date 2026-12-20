/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces

/-!
# Étale restriction on small étale sites of algebraic spaces

An étale morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S` induces the
postcomposition functor `j : X_étale ⥤ Y_étale` on small étale sites, and the
corresponding restriction of sheaves. The same postcomposition on the étale site of
algebraic spaces is `MorphismProperty.Over.map`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MorphismProperty

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Postcomposition with an étale morphism `f : X ⟶ Y` sends schemes étale over `X` to schemes
étale over `Y`. -/
def etaleRestriction {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f] :
    smallEtaleSite X ⥤ smallEtaleSite Y where
  obj U := @smallEtaleSite.mk S Y U.left (U.hom ≫ f)
    { of_etale := fun φ hφ ↦ by
        exact Etale.of_etale (f := f) (φ ≫ U.hom)
          (Etale.of_etale (f := U.hom) φ hφ) }
  map {U V} g := MorphismProperty.CostructuredArrow.homMk g.left trivial
    (by
      change (ofOverFunctor S).map g.left ≫ (V.hom ≫ f) = U.hom ≫ f
      rw [← Category.assoc, smallEtaleSite.w g])
  map_id := fun _ => MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp := fun _ _ => MorphismProperty.CostructuredArrow.Hom.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- The morphism map of `etaleRestriction f` retains the underlying morphism of schemes over `S`. -/
theorem etaleRestriction_map {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    {U V : smallEtaleSite X} (g : U ⟶ V) :
    ((etaleRestriction f).map g).left = g.left :=
  rfl

namespace Etale

end Etale

end AlgebraicGeometry.AlgebraicSpace
