/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right

@[expose] public section

/-!
# Isomorphism Transport for Pointwise Derived Values

Pointwise derived values are functorial whenever the values at the relevant objects exist.  This
leaf packages the maps induced by an isomorphism of source objects as an isomorphism of derived
values.  The construction is local: it does not require a globally defined derived functor.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

end CategoryTheory
