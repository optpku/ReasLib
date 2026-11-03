/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Finite

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.FilteredObject.Finite.CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cochain complex of finite filtered objects is filtered acyclic when its associated-graded
complex is acyclic. -/
abbrev acyclic (K : CochainComplex (FilteredObject.Finite.category C) ℤ) : Prop :=
  ((AssociatedGraded.cochain C).obj K).Acyclic

end CategoryTheory.FilteredObject.Finite.CochainComplex
