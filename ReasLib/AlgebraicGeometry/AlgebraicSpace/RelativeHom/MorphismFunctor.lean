/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver

/-!
# Relative morphisms on schemes over `B`

The functor `Mor_B(Z, X)` on `(Sch/B)^op`, sending a scheme `T` over `B` to
the type of morphisms `Z_T ⟶ X_T` over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {Z B X : AlgebraicSpace S}

/-- The comparison `T' ×_B Z ⟶ T ×_B Z` induced by a morphism of schemes over `B`. -/
def baseChangeMap (z : Z ⟶ B) {σ τ : SchemeOver B} (h : τ ⟶ σ) :
    pullback τ.hom z ⟶ pullback σ.hom z :=
  pullback.map τ.hom z σ.hom z ((ofOverFunctor S).map h.left) (𝟙 Z) (𝟙 B)
    ((Category.comp_id τ.hom).trans (CostructuredArrow.w h).symm)
    ((Category.comp_id z).trans (Category.id_comp z).symm)

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
