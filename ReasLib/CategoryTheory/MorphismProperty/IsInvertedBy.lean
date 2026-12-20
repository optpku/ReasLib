/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphisms obtained from inverted morphisms

This leaf packages the canonical isomorphism obtained by applying a functor which inverts a
morphism property.  It is deliberately independent of localization constructions, so derived,
fibered, and bicategorical applications can share the same data owner.
-/

open CategoryTheory

noncomputable section

universe vC vD uC uD

namespace CategoryTheory.MorphismProperty.IsInvertedBy

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- The canonical isomorphism `F.obj X ≅ F.obj Y` attached to `hF : W.IsInvertedBy F` and
`f : X ⟶ Y` with `W f`. -/
noncomputable def mapIso
    {W : MorphismProperty C} {F : C ⥤ D}
    (hF : W.IsInvertedBy F) {X Y : C} (f : X ⟶ Y) (hf : W f) : F.obj X ≅ F.obj Y :=
  @asIso _ _ _ _ (F.map f) (hF f hf)

/-- Transport an isomorphism `G ≅ F.obj X` across a morphism inverted by `F`. -/
noncomputable def transportIso
    {W : MorphismProperty C} {F : C ⥤ D}
    (hF : W.IsInvertedBy F) {X Y : C} (f : X ⟶ Y) (hf : W f)
    {G : D} (e : G ≅ F.obj X) : G ≅ F.obj Y :=
  e ≪≫ hF.mapIso f hf

end CategoryTheory.MorphismProperty.IsInvertedBy
