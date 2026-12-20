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
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Below Functors on Finite Filtered Complexes

This leaf restricts the graded-piece and forgetful functors to bounded-below cochain complexes
and packages their composites with the bounded-below homotopy quotient.  It is independent of
derived functors and spectral sequences, so those applications can share the same source-level
owners and computation API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.Finite.Plus

namespace GradedPiece

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C]
  [Preadditive C] [HasZeroObject C] [HasCokernels C]

/-- Take the `p`-th associated-graded piece degreewise on bounded-below cochain complexes of
finite filtered objects. -/
@[stacks 05RZ "bounded-below finite filtered graded-piece cochain functor"]
noncomputable abbrev cochain (p : ℤ) :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ CochainComplex.Plus C :=
  (FilteredObject.Finite.AssociatedGraded.functor C ⋙
    GradedObject.eval p).mapCochainComplexPlus

/-- Take the `p`-th associated-graded piece of a bounded-below finite filtered complex and pass
it to the bounded-below homotopy category. -/
@[stacks 05RZ "bounded-below finite filtered graded-piece homotopy functor"]
noncomputable abbrev homotopy (p : ℤ) :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ HomotopyCategory.Plus C :=
  cochain C p ⋙ HomotopyCategory.Plus.quotient C

end GradedPiece

namespace Forget

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C]
  [Preadditive C] [HasZeroObject C]

/-- Forget finite filtrations degreewise on bounded-below cochain complexes. -/
@[stacks 05RZ "bounded-below finite filtered forgetful cochain functor"]
noncomputable abbrev cochain :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ CochainComplex.Plus C :=
  (FilteredObject.Finite.forget C ℤᵒᵖ).mapCochainComplexPlus

/-- Forget finite filtrations on bounded-below cochain complexes and pass to the bounded-below
homotopy category. -/
@[stacks 05RZ "bounded-below finite filtered forgetful homotopy functor"]
noncomputable abbrev homotopy :
    CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ HomotopyCategory.Plus C :=
  cochain C ⋙ HomotopyCategory.Plus.quotient C

end Forget

end CategoryTheory.FilteredObject.Finite.Plus
