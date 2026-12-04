/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# The category of sheaves on a site

This module re-exports the category of sheaves with values in a category `A` on a
site `(C, J)`. It is the full subcategory of `Cᵒᵖ ⥤ A` on the presheaves satisfying
the sheaf condition. The exports include the inclusion into presheaves, evaluation
of sections at an object of `C`, and the equivalence with presheaves for the trivial
Grothendieck topology.
-/

@[expose] public section

namespace CategoryTheory

universe u v w

end CategoryTheory
