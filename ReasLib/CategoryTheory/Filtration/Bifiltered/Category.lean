/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Bifiltered.Morphism

/-! # The category of bifiltered objects -/

@[expose] public section

namespace CategoryTheory.BifilteredObject

variable {C : Type*} [Category* C]

@[simps id_hom comp_hom]
instance : Category (BifilteredObject C) where
  Hom := Hom
  id X :=
    ⟨𝟙 X.obj, FilteredObject.factors (𝟙 X.firstObj), FilteredObject.factors (𝟙 X.secondObj)⟩
  comp f g :=
    ⟨f.hom ≫ g.hom, FilteredObject.factors (f.first ≫ g.first),
      FilteredObject.factors (f.second ≫ g.second)⟩
  id_comp := by intros; apply Hom.ext; exact Category.id_comp _
  comp_id := by intros; apply Hom.ext; exact Category.comp_id _
  assoc := by intros; apply Hom.ext; exact Category.assoc _ _ _

@[ext]
lemma hom_ext {X Y : BifilteredObject C} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Forget the second filtration. -/
noncomputable def first : BifilteredObject C ⥤ FilteredObject C ℤᵒᵖ where
  obj := firstObj
  map := Hom.first
  map_id _ := FilteredObject.hom_ext rfl
  map_comp _ _ := FilteredObject.hom_ext rfl

/-- Exchange the filtrations. -/
def swap : BifilteredObject C ⥤ BifilteredObject C where
  obj := swapObj
  map := Hom.swap
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- Forget the first filtration. -/
noncomputable def second : BifilteredObject C ⥤ FilteredObject C ℤᵒᵖ := swap ⋙ first

lemma first_comp_forget :
    first (C := C) ⋙ FilteredObject.forget = second ⋙ FilteredObject.forget := rfl

end CategoryTheory.BifilteredObject
