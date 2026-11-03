/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.EssentiallySmall

/-!
# Fiber maps of essentially-small ordered refinements

This module attaches the essentially-small object-fiber reindexing map to a
bundled `OrderedRefinement` and exposes its computation and coherence API.
-/

@[expose] public section

open CategoryTheory Opposite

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

section Composition

variable [CategoryTheory.EssentiallySmall.{q} ι''ᵒᵖ]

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

end OrderedRefinement.IsFactorization.EssentiallySmall

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
