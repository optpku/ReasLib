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

public import ReasLib.CategoryTheory.Filtration.Bifiltered.Object

/-! # Bifiltered morphisms -/

@[expose] public section

namespace CategoryTheory.BifilteredObject

variable {C : Type*} [Category* C]

/-- A map preserving both filtrations. -/
@[ext]
structure Hom (X Y : BifilteredObject C) where
  /-- The common underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- Preservation of the first filtration. -/
  preservesFirst (i : ℤᵒᵖ) :
    (Y.firstObj.subobject i).Factors (X.firstFiltration.ι.app i ≫ hom)
  /-- Preservation of the second filtration. -/
  preservesSecond (i : ℤᵒᵖ) :
    (Y.secondObj.subobject i).Factors (X.secondFiltration.ι.app i ≫ hom)

namespace Hom

variable {X Y : BifilteredObject C}

/-- Retain the first filtration. -/
noncomputable def first (f : Hom X Y) : X.firstObj ⟶ Y.firstObj :=
  FilteredObject.homMk' f.hom f.preservesFirst

/-- Retain the second filtration. -/
noncomputable def second (f : Hom X Y) : X.secondObj ⟶ Y.secondObj :=
  FilteredObject.homMk' f.hom f.preservesSecond

/-- Exchange the two filtrations. -/
def swap (f : Hom X Y) : Hom X.swapObj Y.swapObj :=
  ⟨f.hom, f.preservesSecond, f.preservesFirst⟩

end Hom
end CategoryTheory.BifilteredObject
