/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.EssentiallySmall.Fiber
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.PresheafFiber

/-!
# Presheaf-fiber maps of essentially-small ordered refinements

This module attaches the raw presheaf-fiber reindexing map to an
`OrderedRefinement`.  The required element-category colimits remain explicit,
so this is the minimal layer usable without cofilteredness assumptions.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q w₀ w₁ w₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace OrderedRefinement.EssentiallySmall

variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {ι'' : Type w₂} [Preorder ι'']
variable {S : ιᵒᵖ ⥤ C} {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [CategoryTheory.EssentiallySmall.{q} ιᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι'ᵒᵖ]

section Naturality

variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber T).Elementsᵒᵖ (Type q)]

end Naturality

section Composition

variable [CategoryTheory.EssentiallySmall.{q} ι''ᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber T).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber U).Elementsᵒᵖ (Type q)]

end Composition

end OrderedRefinement.EssentiallySmall

namespace OrderedRefinement.IsFactorization.EssentiallySmall

variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {ι'' : Type w₂} [Preorder ι'']
variable {S : ιᵒᵖ ⥤ C} {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [CategoryTheory.EssentiallySmall.{q} ιᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι'ᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι''ᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber T).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber U).Elementsᵒᵖ (Type q)]

end OrderedRefinement.IsFactorization.EssentiallySmall

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
