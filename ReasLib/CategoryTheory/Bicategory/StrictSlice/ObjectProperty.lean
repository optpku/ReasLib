/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictSlice
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object properties on strict slices

An object property on a bicategory induces the property that the domain of a
strict-slice object satisfies it.  This is the canonical owner for strict
slices of full subbicategories.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.ObjectProperty

open Bicategory
open scoped Bicategory

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]

end CategoryTheory.ObjectProperty
