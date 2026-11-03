/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.Fiber

/-!
# Fiber maps of ordered refinements

This module attaches object-fiber maps to bundled `OrderedRefinement` data and
provides identity, composition, and factorization computation rules.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v q w₀ w₁ w₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.OrderedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {ι'' : Type w₂} [Preorder ι'']
variable {S : ιᵒᵖ ⥤ C} {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [InitiallySmall.{q} ιᵒᵖ] [InitiallySmall.{q} ι'ᵒᵖ]

section Composition

variable [InitiallySmall.{q} ι''ᵒᵖ]

end Composition

namespace IsFactorization

variable [InitiallySmall.{q} ι''ᵒᵖ]

end IsFactorization

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.OrderedRefinement
