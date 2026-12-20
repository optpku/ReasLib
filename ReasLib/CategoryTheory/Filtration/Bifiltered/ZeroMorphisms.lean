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

public import ReasLib.CategoryTheory.Filtration.Bifiltered.Category
public import ReasLib.CategoryTheory.Filtration.Preadditive

/-! # Zero morphisms of bifiltered objects -/

@[expose] public section

namespace CategoryTheory.BifilteredObject

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

instance {X Y : BifilteredObject C} : Zero (X ⟶ Y) :=
  ⟨⟨0, FilteredObject.factors (0 : X.firstObj ⟶ Y.firstObj),
    FilteredObject.factors (0 : X.secondObj ⟶ Y.secondObj)⟩⟩

@[simp] lemma zero_hom {X Y : BifilteredObject C} : (0 : X ⟶ Y).hom = 0 := rfl

instance : HasZeroMorphisms (BifilteredObject C) where
  comp_zero _ _ := hom_ext (by simp)
  zero_comp _ {_ _} _ := hom_ext (by simp)

instance : (first (C := C)).PreservesZeroMorphisms where
  map_zero _ _ := FilteredObject.hom_ext rfl

instance : (second (C := C)).PreservesZeroMorphisms where
  map_zero _ _ := FilteredObject.hom_ext rfl

end CategoryTheory.BifilteredObject
