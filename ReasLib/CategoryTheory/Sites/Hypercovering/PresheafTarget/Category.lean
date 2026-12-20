/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.InducedCategory
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.LocalHypercover

/-!
# Morphisms of presheaf-target hypercoverings

Hypercoverings of a fixed presheaf form the induced subcategory of the costructured-arrow
category whose objects are their augmentations.  Consequently a morphism is a simplicial map of
semi-representable families whose induced presheaf map commutes with the augmentations.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

namespace HypercoveringOf

/-- Applying `Limits.FormalCoproduct.toPresheaf` degreewise to a simplicial
semi-representable family. -/
abbrev simplicialPresheafFunctor :
    SimplicialObject (SR(C)) ⥤ SimplicialObject (Cᵒᵖ ⥤ Type (max w v)) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ (SR(C))
    (Cᵒᵖ ⥤ Type (max w v))).obj Limits.FormalCoproduct.toPresheaf

namespace Hom

end Hom

end HypercoveringOf

end CategoryTheory
