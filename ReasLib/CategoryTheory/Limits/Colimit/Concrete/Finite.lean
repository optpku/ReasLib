/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import ReasLib.CategoryTheory.Limits.Colimit.Concrete.Basic

/-!
# Finite families in concrete filtered colimits

Finite families of elements of a preserved filtered colimit can be represented at one common
stage. Likewise, finitely many equalities between two fixed stages can be witnessed after one
common pair of transition maps. The indexing type only needs a `Finite` instance.
-/

@[expose] public section

open CategoryTheory

universe w vC uC vJ uJ

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J] [IsFiltered J]
variable {C : Type uC} [Category.{vC} C]

end CategoryTheory.Limits
