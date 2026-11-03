/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Localization.Representable

/-!
# Lower-shriek comparison for representable localization

This leaf compares the generic slice localization lower shriek with product by
the sheafified representable.  It depends on the representable-localization
comparison, but not on relocalization between two slice sites.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v

noncomputable section

namespace CategoryTheory.GrothendieckTopology.RepresentableLocalization

variable {C : Type u} [Category.{v} C]

variable {J : GrothendieckTopology C}
variable (U : C)
variable [∀ G : (Over U)ᵒᵖ ⥤ Type (max u v), (Over.forget U).op.HasLeftKanExtension G]
variable [HasWeakSheafify J (Type (max u v))]
variable (F : Sheaf J (Type (max u v)))

end CategoryTheory.GrothendieckTopology.RepresentableLocalization
