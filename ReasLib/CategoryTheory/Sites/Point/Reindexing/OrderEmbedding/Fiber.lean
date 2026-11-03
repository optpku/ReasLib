/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Reindexing.Fiber
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.Basic

/-!
# Fiber maps for order-embedding reindexing

This module specializes neutral inverse-system fiber reindexing to functors
induced by order embeddings, including canonical-universe conveniences.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v q w₀ w₁ w₂

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing.OrderEmbedding

variable {C : Type u} [Category.{v} C]
variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₁} [Preorder ι']
variable {S : ιᵒᵖ ⥤ C}

section ExplicitUniverse

variable [LocallySmall.{q} C]
variable [InitiallySmall.{q} ιᵒᵖ] [InitiallySmall.{q} ι'ᵒᵖ]

namespace fiber

namespace app

end app

section Composition

variable {ι'' : Type w₂} [Preorder ι'']
variable [InitiallySmall.{q} ι''ᵒᵖ]
variable {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}

end Composition

end fiber

end ExplicitUniverse

section CanonicalUniverse

variable [LocallySmall.{max u v w₀ w₁} C]
variable [InitiallySmall.{max u v w₀ w₁} ιᵒᵖ]
  [InitiallySmall.{max u v w₀ w₁} ι'ᵒᵖ]

namespace fiberMax

namespace app

end app

end fiberMax

end CanonicalUniverse

section CanonicalUniverseComposition

variable {ι : Type w₀} [Preorder ι]
variable {ι' : Type w₀} [Preorder ι']
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{max u v w₀} C]
variable [InitiallySmall.{max u v w₀} ιᵒᵖ]
  [InitiallySmall.{max u v w₀} ι'ᵒᵖ]

namespace fiberMax

section Composition

variable {ι'' : Type w₀} [Preorder ι'']
variable [InitiallySmall.{max u v w₀} ι''ᵒᵖ]
variable {T : ι'ᵒᵖ ⥤ C} {U : ι''ᵒᵖ ⥤ C}

end Composition

end fiberMax

end CanonicalUniverseComposition

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.Reindexing.OrderEmbedding
