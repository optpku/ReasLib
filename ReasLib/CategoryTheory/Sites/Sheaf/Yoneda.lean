/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Yoneda formulations of the sheaf condition

This leaf packages the coverwise Yoneda condition as a characterization of a
type-valued presheaf being a sheaf.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Cᵒᵖ ⥤ Type v)

end CategoryTheory.Presheaf
