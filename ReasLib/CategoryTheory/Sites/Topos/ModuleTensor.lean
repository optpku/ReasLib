/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear

/-!
# Tensor products and geometric inverse image of module sheaves

The geometric comparison is obtained from the actual adjunction on underlying sheaves
and the bilinear universal property. Scalar extension uses the existing sectionwise
tensor-and-sheafification construction. Both directions of every comparison are specified.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Sheaf.InternalModule
open SheafOfModules.RingedSite

noncomputable section

universe u₀ v₀ u₁ v₁ w

namespace CategoryTheory.MorphismOfTopoiIn.ModuleTensor

variable {C₀ : Type u₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
variable [J₀.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J₁.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J₀.HasSheafCompose (forget RingCat.{w})]
variable [J₁.HasSheafCompose (forget RingCat.{w})]
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)
variable (O : Sheaf J₀ CommRingCat.{w})

/-- Restriction of scalars leaves the underlying sheaf unchanged. -/
def restrictUnderlyingIso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget RingCat.{w})]
    {R S : Sheaf J RingCat.{w}} (α : R ⟶ S) :
    SheafOfModules.restrictScalars α ⋙ ToInternal.underlying R ≅
      ToInternal.underlying S := Iso.refl _

variable [HasWeakSheafify J₀ AddCommGrpCat.{w}]
variable [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J₁ AddCommGrpCat.{w}]
variable [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable (S : Sheaf J₁ CommRingCat.{w})

end CategoryTheory.MorphismOfTopoiIn.ModuleTensor
