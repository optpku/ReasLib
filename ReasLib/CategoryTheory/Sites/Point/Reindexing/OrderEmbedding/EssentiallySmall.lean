/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Reindexing.EssentiallySmall
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.Basic

/-!
# Order-embedding reindexing for essentially-small inverse systems

This module specializes essentially-small fiber reindexing to order embeddings
without requiring a bundled `OrderedRefinement` value.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v q w₀ w₁ w₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing.OrderEmbedding

namespace EssentiallySmall

variable {C : Type u} [Category.{v} C]
variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {S : ιᵒᵖ ⥤ C}

section ExplicitUniverse

variable [LocallySmall.{q} C]
variable [CategoryTheory.EssentiallySmall.{q} ιᵒᵖ]
  [CategoryTheory.EssentiallySmall.{q} ι'ᵒᵖ]

/-- Internal smallness bridge used by the essentially-small order-embedding interface. -/
local instance sourceInitiallySmallOfEssentiallySmall : InitiallySmall.{q} ιᵒᵖ :=
  initiallySmall_of_essentiallySmall ιᵒᵖ

/-- Internal smallness bridge used by the essentially-small order-embedding interface. -/
local instance targetInitiallySmallOfEssentiallySmall : InitiallySmall.{q} ι'ᵒᵖ :=
  initiallySmall_of_essentiallySmall ι'ᵒᵖ

namespace fiberMap

namespace app

end app

section Composition

variable {ι'' : Type w₂} [Preorder ι'']
variable [CategoryTheory.EssentiallySmall.{q} ι''ᵒᵖ]
variable {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}

end Composition

end fiberMap

end ExplicitUniverse

section CanonicalUniverse

variable [LocallySmall.{max u v w₀ w₁} C]
variable [CategoryTheory.EssentiallySmall.{max u v w₀ w₁} ιᵒᵖ]
  [CategoryTheory.EssentiallySmall.{max u v w₀ w₁} ι'ᵒᵖ]

namespace fiberMapMax

namespace app

end app

end fiberMapMax

end CanonicalUniverse

end EssentiallySmall

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing.OrderEmbedding
