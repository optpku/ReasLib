/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Coproduct

/-!
# Pullback of scheme descent data along a morphism of families

This module specializes pseudofunctorial pullback of descent data to fixed-target families of
schemes and compares it with pullback along the induced morphism of coproducts.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

variable {S S' : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S'}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}
variable {base : S' ⟶ S}

/-- The morphism between coproducts induced by a morphism of fixed-target scheme families. -/
noncomputable def coproductMapOfHom [Small.{u} 𝒰.index] [Small.{u} 𝒱.index]
    (φ : SemiRepresentableFamily.Over.Hom
      (SemiRepresentableFamily.Over.map (Over.map base) 𝒰) 𝒱) :
    (∐ fun i ↦ (𝒰.obj i).left) ⟶ ∐ fun j ↦ (𝒱.obj j).left :=
  Sigma.desc fun i ↦ (φ.f i).left ≫ Sigma.ι (fun j ↦ (𝒱.obj j).left) (φ.α i)

end AlgebraicGeometry.Scheme.DescentData.Pullback
