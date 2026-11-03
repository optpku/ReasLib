/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.EssentiallySmall.PresheafFiber

/-!
# Separation under ordered refinements

This leaf supplies computation rules for the neutral
`OrderedRefinement.EssentiallySmall.Separates` predicate.  It is independent of
saturation-stage packaging.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r' r''

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement.EssentiallySmall.Separates

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable (S : ιᵒᵖ ⥤ C)
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]

section Composition

variable {ι' : Type r'} [Preorder ι']
variable {ι'' : Type r''} [Preorder ι'']
variable {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}
variable [EssentiallySmall.{q} ι'ᵒᵖ] [EssentiallySmall.{q} ι''ᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber T).Elementsᵒᵖ (Type q)]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber U).Elementsᵒᵖ (Type q)]

end Composition

end OrderedRefinement.EssentiallySmall.Separates
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
