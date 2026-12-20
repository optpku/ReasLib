/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Domain
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.Localization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Shifts of Pointwise Right-Derived Values

This leaf constructs the shift transport for pointwise right-derived values over an arbitrary
shift-compatible localization class.  The reindexing equivalence is public because it is useful
when comparing derived diagrams; the auxiliary cocones remain private implementation data.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.RightDerived.Value.Shift

/-- shifting the target of a right comma diagram gives the canonical equivalence
between the diagram at `X` and the diagram at `X⟦n⟧`. -/
@[stacks 05SU]
noncomputable def forwardEquivalence
    [HasShift D ℤ] [S.IsCompatibleWithShift ℤ] (X : D) (n : ℤ) :
    CostructuredArrow S.Q (S.Q.obj X) ≌ CostructuredArrow S.Q (S.Q.obj (X⟦n⟧)) :=
  (Functor.asEquivalence
      (CostructuredArrow.post S.Q (shiftFunctor S.Localization n) (S.Q.obj X))).trans
    ((CostructuredArrow.mapNatIso (S.Q.commShiftIso n).symm).trans
      ((CostructuredArrow.mapIso ((S.Q.commShiftIso n).app X).symm).trans
        (CostructuredArrow.pre (shiftFunctor D n) S.Q (S.Q.obj (X⟦n⟧))).asEquivalence))

/-- the inverse right-comma reindexing functor used to compare pointwise
right-derived diagrams before and after a shift. -/
@[stacks 05SU]
noncomputable def indexFunctor
    [HasShift D ℤ] [S.IsCompatibleWithShift ℤ] (X : D) (n : ℤ) :
    CostructuredArrow S.Q (S.Q.obj (X⟦n⟧)) ⥤ CostructuredArrow S.Q (S.Q.obj X) :=
  (forwardEquivalence (S := S) X n).inverse

/-- The right-comma reindexing equivalence in the direction used by pointwise colimit
constructions.  Unlike `.symm`, its forward functor is definitionally
`indexFunctor`, which makes it suitable for transport APIs indexed by an
equivalence. -/
@[stacks 05SU]
noncomputable def indexEquivalence
    [HasShift D ℤ] [S.IsCompatibleWithShift ℤ] (X : D) (n : ℤ) :
    CostructuredArrow S.Q (S.Q.obj (X⟦n⟧)) ≌ CostructuredArrow S.Q (S.Q.obj X) :=
  Equivalence.mk
    (indexFunctor (S := S) X n)
    (forwardEquivalence (S := S) X n).functor
    (forwardEquivalence (S := S) X n).counitIso.symm
    (forwardEquivalence (S := S) X n).unitIso.symm

end Functor.RightDerived.Value.Shift

end CategoryTheory
