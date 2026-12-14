/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Finite

/-!
# Acyclicity of finite filtered cochain complexes

A cochain complex of finite filtered objects in an abelian category is filtered acyclic
when its associated graded cochain complex has zero cohomology in every degree.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Finite.CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cochain complex of finite filtered objects is filtered acyclic when its associated-graded
complex is acyclic. -/
abbrev acyclic (K : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) : Prop :=
  ((AssociatedGraded.cochain C).obj K).Acyclic

end CategoryTheory.DecreasingFilteredObject.Finite.CochainComplex
