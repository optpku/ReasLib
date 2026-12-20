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
# Filtration quotients of bounded-below finite filtered complexes

Quotient-by-`F^p` evaluation restricts to finite filtered objects and lifts canonically to
bounded-below cochain complexes by composition of the existing functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.Finite.Quotient

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C]
  [Preadditive C] [HasZeroObject C] [HasCokernels C]

/-- Evaluate the `p`-th filtration quotient of a finite filtered object. -/
noncomputable abbrev functor (p : ℤ) :
    FilteredObject.Finite C ℤᵒᵖ ⥤ C :=
  FilteredObject.Finite.inclusion C ℤᵒᵖ ⋙ FilteredObject.quot (op p)

/-- Evaluate the `p`-th filtration quotient degreewise on bounded-below complexes of finite
filtered objects. -/
noncomputable abbrev cochain (p : ℤ) :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ CochainComplex.Plus C :=
  (functor C p).mapCochainComplexPlus

end CategoryTheory.FilteredObject.Finite.Quotient
