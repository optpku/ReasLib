/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteProjective

/-!
# Filtered finite projective objects

The filtered finite-projectivity predicate and its canonical instances are
available from their shared mathematical owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FilteredObject
open scoped ZeroObject FilteredObject.Finite

universe u v

variable {R : Type u} [Ring R]

#check (CategoryTheory.FilteredObject.IsFilteredFiniteProjective :
    FilteredObject (ModuleCat.{v} R) → Prop)

