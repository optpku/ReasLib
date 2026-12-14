/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteCategory
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Quotient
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

namespace CategoryTheory.DecreasingFilteredObject.Finite.Plus

namespace GradedPiece

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C]
  [Preadditive C] [HasZeroObject C] [HasCokernels C]

/-- Take the `p`-th associated-graded piece degreewise on bounded-below cochain complexes of
finite filtered objects. -/
@[stacks 05RZ "bounded-below finite filtered graded-piece cochain functor"]
noncomputable abbrev cochain (p : ℤ) :
    CochainComplex.Plus (DecreasingFilteredObject.Finite.category C) ⥤ CochainComplex.Plus C :=
  (DecreasingFilteredObject.Finite.AssociatedGraded.functor C ⋙
    GradedObject.eval p).mapCochainComplexPlus

namespace cochain

end cochain

/-- Take the `p`-th associated-graded piece of a bounded-below finite filtered complex and pass
it to the bounded-below homotopy category. -/
@[stacks 05RZ "bounded-below finite filtered graded-piece homotopy functor"]
noncomputable abbrev homotopy (p : ℤ) :
    CochainComplex.Plus (DecreasingFilteredObject.Finite.category C) ⥤ HomotopyCategory.Plus C :=
  cochain C p ⋙ HomotopyCategory.Plus.quotient C

namespace homotopy

end homotopy

end GradedPiece

namespace Forget

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C]
  [Preadditive C] [HasZeroObject C]

/-- Forget finite filtrations degreewise on bounded-below cochain complexes. -/
@[stacks 05RZ "bounded-below finite filtered forgetful cochain functor"]
noncomputable abbrev cochain :
    CochainComplex.Plus (DecreasingFilteredObject.Finite.category C) ⥤ CochainComplex.Plus C :=
  (DecreasingFilteredObject.Finite.Forget.functor C).mapCochainComplexPlus

namespace cochain

end cochain

/-- Forget finite filtrations on bounded-below cochain complexes and pass to the bounded-below
homotopy category. -/
@[stacks 05RZ "bounded-below finite filtered forgetful homotopy functor"]
noncomputable abbrev homotopy :
    CochainComplex.Plus (DecreasingFilteredObject.Finite.category C) ⥤ HomotopyCategory.Plus C :=
  cochain C ⋙ HomotopyCategory.Plus.quotient C

namespace homotopy

end homotopy

end Forget

end CategoryTheory.DecreasingFilteredObject.Finite.Plus
