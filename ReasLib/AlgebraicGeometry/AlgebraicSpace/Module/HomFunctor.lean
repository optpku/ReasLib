/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# The Hom functor of quasi-coherent modules on an algebraic space

This module constructs the contravariant functor on schemes over `B` sending a
test scheme `T` to the type of `𝒪_{X_T}`-module maps `F_T ⟶ G_T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical map `X_{T'} ⟶ X_T` induced by a morphism of schemes over `B`. -/
def baseChangeSpaceMap (f : X ⟶ B) {σ τ : SchemeOver B} (h : τ ⟶ σ) :
    baseChangeSpace f τ.hom ⟶ baseChangeSpace f σ.hom :=
  Limits.pullback.map f τ.hom f σ.hom (𝟙 X) ((ofOverFunctor S).map h.left) (𝟙 B)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id τ.hom).trans (CostructuredArrow.w h).symm)

end AlgebraicGeometry.AlgebraicSpace.Modules
