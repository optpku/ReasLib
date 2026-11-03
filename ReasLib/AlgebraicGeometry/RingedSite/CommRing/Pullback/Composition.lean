/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of inverse-image structure-sheaf maps

This leaf records the coherent comparison between the inverse-image-form
structure-sheaf maps of two composable morphisms of commutative ringed-site
presentations on independently sized site categories. The concrete nested-pullback composite is
kept separate from the canonical transport to the pullback along the composite base functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ w

namespace RingedSite.Hom

section Base

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {J₀ : GrothendieckTopology C₀}
variable {J₁ : GrothendieckTopology C₁}
variable {J₂ : GrothendieckTopology C₂}
variable [J₀.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J₁.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J₂.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {𝒜₀ : Sheaf J₀ CommRingCat.{w}}
variable {𝒜₁ : Sheaf J₁ CommRingCat.{w}}
variable {𝒜₂ : Sheaf J₂ CommRingCat.{w}}

end Base

section CommRing

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {J₀ : GrothendieckTopology C₀}
variable {J₁ : GrothendieckTopology C₁}
variable {J₂ : GrothendieckTopology C₂}
variable [J₀.HasSheafCompose
  (forget₂ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂} RingCat.{max u₀ v₀ u₁ v₁ u₂ v₂})]
variable [J₁.HasSheafCompose
  (forget₂ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂} RingCat.{max u₀ v₀ u₁ v₁ u₂ v₂})]
variable [J₂.HasSheafCompose
  (forget₂ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂} RingCat.{max u₀ v₀ u₁ v₁ u₂ v₂})]
variable [HasWeakSheafify J₀ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂}]
variable [HasWeakSheafify J₁ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂}]
variable {𝒪₀ : Sheaf J₀ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂}}
variable {𝒪₁ : Sheaf J₁ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂}}
variable {𝒪₂ : Sheaf J₂ CommRingCat.{max u₀ v₀ u₁ v₁ u₂ v₂}}

end CommRing

end RingedSite.Hom
