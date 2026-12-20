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

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteCategory
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Filtration Stages of Bounded-Below Finite Filtered Complexes

This leaf restricts stage evaluation to finite filtered objects and lifts it canonically to
bounded-below cochain complexes and their homotopy category.  Each layer is obtained by composing
existing functors, so the construction introduces neither new functor laws nor choices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.Finite.Stage

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C]
  [Preadditive C] [HasZeroObject C]

/-- Evaluate the `p`-th filtration stage of a finite filtered object. -/
@[stacks 05RZ "finite filtered stage functor"]
noncomputable abbrev functor (p : ℤ) :
    FilteredObject.Finite C ℤᵒᵖ ⥤ C :=
  FilteredObject.Finite.inclusion C ℤᵒᵖ ⋙ FilteredObject.eval (op p)

/-- Evaluate the `p`-th filtration stage degreewise on bounded-below complexes of finite
filtered objects. -/
@[stacks 05RZ "bounded-below finite filtered stage cochain functor"]
noncomputable abbrev cochain (p : ℤ) :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ CochainComplex.Plus C :=
  (functor C p).mapCochainComplexPlus

/-- Evaluate the `p`-th stage of a bounded-below finite filtered complex and pass to the
bounded-below homotopy category. -/
@[stacks 05RZ "bounded-below finite filtered stage homotopy functor"]
noncomputable abbrev homotopy (p : ℤ) :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ HomotopyCategory.Plus C :=
  cochain C p ⋙ HomotopyCategory.Plus.quotient C

end CategoryTheory.FilteredObject.Finite.Stage
