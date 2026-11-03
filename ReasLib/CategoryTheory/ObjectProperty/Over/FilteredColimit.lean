/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Over.Basic

/-!
# Filtered colimits from selected objects over a target

This leaf records the final-subcategory criterion that transfers a filtered
colimit presentation to a selected family of objects over a fixed target.  The
underlying diagram and cocone belong to `ObjectProperty.Over.Basic`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CategoryTheory.ObjectProperty.Over

variable {C : Type u} [Category.{v} C] {X : C}

end CategoryTheory.ObjectProperty.Over
