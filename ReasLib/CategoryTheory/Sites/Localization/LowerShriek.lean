/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves

/-!
# Exactness properties of slice localization lower shriek

These statements concern the left adjoint induced by the forgetful functor
`Over.forget U : Over U ⥤ C`.  They do not depend on an identification of the
slice topos with objects over a representable sheaf, so they are owned by the
generic slice-localization layer.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.GrothendieckTopology.Localization.LowerShriek

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} (U : C)
variable [∀ G : (Over U)ᵒᵖ ⥤ Type (max u v), (Over.forget U).op.HasLeftKanExtension G]
variable [HasWeakSheafify J (Type (max u v))]

end CategoryTheory.GrothendieckTopology.Localization.LowerShriek
