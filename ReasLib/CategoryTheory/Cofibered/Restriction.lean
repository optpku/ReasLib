/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Restriction of the base of a cofibered category

If `p : F ⥤ C` is cofibered in groupoids and `P` is a full subcategory of `C`, the restriction
`p.restrictTo P` is the induced functor from the full subcategory of objects of `F` lying over
objects of `P` to `P`.
-/

@[expose] public section

universe u v uF vF

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

/-- Restriction of a functor `p : F ⥤ C` along a full subcategory of the base. The source is the
full subcategory of `F` on objects lying over selected objects of `C`. -/
def Functor.restrictTo (p : F ⥤ C) (P : ObjectProperty C) :
    (P.inverseImage p).FullSubcategory ⥤ P.FullSubcategory :=
  P.lift ((P.inverseImage p).ι ⋙ p) fun x => x.property

end CategoryTheory
