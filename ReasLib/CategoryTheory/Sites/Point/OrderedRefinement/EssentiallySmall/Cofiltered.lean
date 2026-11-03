/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.EssentiallySmall.PresheafFiber

/-!
# Cofiltered presheaf-fiber maps of ordered refinements

For essentially-small inverse systems indexed by nonempty directed preorders,
this module supplies ordered-refinement maps on presheaf fibers without asking
downstream callers to provide element-category colimit instances.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v q w₀ w₁ w₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace OrderedRefinement.EssentiallySmall.Cofiltered

variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {ι'' : Type w₂} [Preorder ι'']
variable {S : ιᵒᵖ ⥤ C} {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [CategoryTheory.EssentiallySmall.{q} ιᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι'ᵒᵖ]
variable [Nonempty ι] [IsDirected ι (· ≤ ·)]
variable [Nonempty ι'] [IsDirected ι' (· ≤ ·)]

section Composition

variable [CategoryTheory.EssentiallySmall.{q} ι''ᵒᵖ]
variable [Nonempty ι''] [IsDirected ι'' (· ≤ ·)]

end Composition

end OrderedRefinement.EssentiallySmall.Cofiltered

namespace OrderedRefinement.IsFactorization.EssentiallySmall.Cofiltered

variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {ι'' : Type w₂} [Preorder ι'']
variable {S : ιᵒᵖ ⥤ C} {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [CategoryTheory.EssentiallySmall.{q} ιᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι'ᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι''ᵒᵖ]
variable [Nonempty ι] [IsDirected ι (· ≤ ·)]
variable [Nonempty ι'] [IsDirected ι' (· ≤ ·)]
variable [Nonempty ι''] [IsDirected ι'' (· ≤ ·)]

end OrderedRefinement.IsFactorization.EssentiallySmall.Cofiltered

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
