/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural transformations between restricted functors

Ambient natural transformations and natural isomorphisms restrict to full
subcategories whenever their endpoint functors preserve the selected object
properties.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {P : ObjectProperty C} {Q : ObjectProperty D}

/-- Restrict an ambient natural transformation to the selected full
subcategories. -/
@[stacks 001D "restriction of a natural transformation to full subcategories"]
def natTrans {F G : C ⥤ D}
    (hF : P ≤ Q.inverseImage F) (hG : P ≤ Q.inverseImage G)
    (α : F ⟶ G) : restrict F hF ⟶ restrict G hG :=
  (Q.fullyFaithfulι.whiskeringRight P.FullSubcategory).preimage
    (Functor.whiskerLeft P.ι α)

/-- Restrict an ambient natural isomorphism to the selected full
subcategories. -/
@[stacks 001D "restriction of a natural isomorphism to full subcategories"]
def natIso {F G : C ⥤ D}
    (hF : P ≤ Q.inverseImage F) (hG : P ≤ Q.inverseImage G)
    (e : F ≅ G) : restrict F hF ≅ restrict G hG :=
  (Q.fullyFaithfulι.whiskeringRight P.FullSubcategory).preimageIso
    (Functor.isoWhiskerLeft P.ι e)

end CategoryTheory.ObjectProperty.FullSubcategory.restrict
