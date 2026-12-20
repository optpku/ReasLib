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

public import ReasLib.CategoryTheory.Filtration.Complex.Finite

/-!
# Acyclicity of finite filtered cochain complexes

A cochain complex of finite filtered objects in an abelian category is filtered acyclic
when its associated graded cochain complex has zero cohomology in every degree.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.FilteredObject.Finite.CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cochain complex of finite filtered objects is filtered acyclic when its associated-graded
complex is acyclic. -/
abbrev acyclic (K : CochainComplex (FilteredObject.Finite C ℤᵒᵖ) ℤ) : Prop :=
  ((AssociatedGraded.cochain C).obj K).Acyclic

end CategoryTheory.FilteredObject.Finite.CochainComplex
