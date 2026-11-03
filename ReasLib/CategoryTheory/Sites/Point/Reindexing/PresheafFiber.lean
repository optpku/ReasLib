/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.PresheafFiber.Map
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.PresheafFiber
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.EssentiallySmall

/-!
# Presheaf-fiber maps for reindexed inverse systems

Fiber reindexing induces maps on raw presheaf fibers.  The cofiltered
specialization derives the required element-category colimits internally.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q w₀ w₁ w₂ v₀ v₁ v₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing

namespace EssentiallySmall

variable {C : Type u} [Category.{v} C]
variable {I : Type w₀} [Category.{v₀} I]
variable {I' : Type w₁} [Category.{v₁} I']
variable {S : Iᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} Iᵒᵖ] [EssentiallySmall.{q} I'ᵒᵖ]

section Naturality

variable {T : I'ᵒᵖ ⥤ C}
variable [HasColimitsOfShape
  (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape
  (EssentiallySmallFiber.fiber T).Elementsᵒᵖ (Type q)]

end Naturality

section Composition

variable {I'' : Type w₂} [Category.{v₂} I'']
variable [EssentiallySmall.{q} I''ᵒᵖ]
variable {T : I'ᵒᵖ ⥤ C} {U : I''ᵒᵖ ⥤ C}

end Composition

namespace Cofiltered

variable [IsCofiltered Iᵒᵖ] [IsCofiltered I'ᵒᵖ]

section Composition

variable {I'' : Type w₂} [Category.{v₂} I'']
variable [EssentiallySmall.{q} I''ᵒᵖ] [IsCofiltered I''ᵒᵖ]
variable {T : I'ᵒᵖ ⥤ C} {U : I''ᵒᵖ ⥤ C}

end Composition

end Cofiltered

end EssentiallySmall

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing
