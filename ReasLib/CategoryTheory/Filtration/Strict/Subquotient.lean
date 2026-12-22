/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Comparison
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Stage
public import ReasLib.CategoryTheory.Subobject.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict Subquotients of Filtered Objects

This file lifts the canonical subquotient API from
`ReasLib.CategoryTheory.Subobject.Quotient` to filtered objects.  The underlying object and map
remain the shared categorical constructions; this layer owns only the induced filtrations and
their strictness comparison.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

noncomputable section

namespace CategoryTheory.FilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
namespace Subobject.Subquotient

variable (A : FilteredObject C) {X Y : CategoryTheory.Subobject A.obj}

/-- The subquotient `Y / X`, equipped with the filtration induced from `A / X`. -/
abbrev object (hXY : X ≤ Y) : FilteredObject C :=
  (FilteredObject.Subobject.quotient A X).subobject
    (CategoryTheory.subobjectSubquotientSubobject hXY)

end Subobject.Subquotient

end CategoryTheory.FilteredObject
