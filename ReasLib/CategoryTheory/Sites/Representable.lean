/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Representable sheaves on a subcanonical site

For an object `U` of a subcanonical site, the presheaf sending `X` to
`X ⟶ U` satisfies the sheaf condition. The definition `representableSheaf`
packages this Yoneda presheaf as a sheaf, and `representableSheaf_obj`
identifies its underlying presheaf.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]

/-- The representable sheaf associated to an object of a subcanonical site is its
Yoneda presheaf, regarded as a sheaf. -/
def representableSheaf (U : C) : Sheaf J (Type v) :=
  J.yoneda.obj U

/-- The underlying presheaf of a representable sheaf is the Yoneda presheaf. -/
@[simp]
theorem representableSheaf_obj (U : C) :
    (J.representableSheaf U).obj = CategoryTheory.yoneda.obj U := rfl

end CategoryTheory.GrothendieckTopology
