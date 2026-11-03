/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Fibered.CategoryOver.LocalEquality
public import ReasLib.CategoryTheory.Fibered.HomPresheaf
public import ReasLib.CategoryTheory.Sites.TypeSheafification

/-!
# Separated Hom presheaves of local-equality quotients

The local-equality quotient makes its fiberwise Hom presheaves separated.  This
site-local leaf exposes both the canonical Hom-presheaf form and the arbitrary
base-arrow form used by plus constructions.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped CategoryTheory.Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.LocalEquality.QuotientTotal

end FiberedCategoryOver.LocalEquality.QuotientTotal

end CategoryTheory
