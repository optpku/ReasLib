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

public import ReasLib.CategoryTheory.Filtration.Basic

@[expose] public section

/-!
# Bifiltered objects

A bifiltered object carries two decreasing filtrations by subobjects of one common underlying
object. This strict common-object model is the neutral owner for bifiltered complexes.
-/

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- An object equipped with two decreasing `ℤ`-indexed filtrations on the same underlying
object. -/
@[stacks 0ESK "bifiltered object"]
structure BifilteredObject where
  /-- The common underlying object. -/
  obj : C
  /-- The first decreasing filtration. -/
  firstFiltration : Filtration obj ℤᵒᵖ
  /-- The second decreasing filtration. -/
  secondFiltration : Filtration obj ℤᵒᵖ

namespace BifilteredObject

variable {C}

/-- The filtered object obtained by retaining the first filtration. -/
def firstObj (X : BifilteredObject C) : FilteredObject C ℤᵒᵖ where
  X := X.obj
  filtration := X.firstFiltration

/-- The filtered object obtained by retaining the second filtration. -/
def secondObj (X : BifilteredObject C) : FilteredObject C ℤᵒᵖ where
  X := X.obj
  filtration := X.secondFiltration

/-- Exchange the two filtrations of a bifiltered object. -/
def swapObj (X : BifilteredObject C) : BifilteredObject C where
  obj := X.obj
  firstFiltration := X.secondFiltration
  secondFiltration := X.firstFiltration

end BifilteredObject

end CategoryTheory
