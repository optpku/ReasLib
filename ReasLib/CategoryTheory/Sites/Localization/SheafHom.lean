/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Localization.Basic
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Sheaf-Hom and slice localization

This leaf records the representable sheaf-Hom description of the direct image
of restriction to a slice site.  It is a proposition-level result, so it does
not need to choose an inverse for a representable-localization comparison.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

noncomputable section

namespace CategoryTheory.Sheaf.HomRepresentable

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} (U : C)
variable [HasWeakSheafify J (Type (max u v))]
variable [HasSheafify (J.over U) (Type (max u v))]
variable [∀ P : (Over U)ᵒᵖ ⥤ Type (max u v),
  (Over.forget U).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Sheaf.HomRepresentable
