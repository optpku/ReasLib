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
# Shifts of Pointwise Left-Derived Values

This leaf is the left-derived counterpart of `PointwiseValue.Shift.Right`.  It constructs the shift
transport for pointwise limit presentations over an arbitrary shift-compatible localization
class, while exposing only the reindexing and comparison API useful to consumers.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.LeftDerived.Value.Shift

/-- shifting the target of a left comma diagram gives the canonical equivalence
between the diagram at `X` and the diagram at `X⟦n⟧`. -/
@[stacks 05SU]
noncomputable def forwardEquivalence
    [HasShift D ℤ] [S.IsCompatibleWithShift ℤ] (X : D) (n : ℤ) :
    StructuredArrow (S.Q.obj X) S.Q ≌ StructuredArrow (S.Q.obj (X⟦n⟧)) S.Q :=
  (Functor.asEquivalence
      (StructuredArrow.post (S.Q.obj X) S.Q (shiftFunctor S.Localization n))).trans
    ((StructuredArrow.mapNatIso (S.Q.commShiftIso n).symm).trans
      ((StructuredArrow.mapIso ((S.Q.commShiftIso n).app X).symm).trans
        (StructuredArrow.pre (S.Q.obj (X⟦n⟧)) (shiftFunctor D n) S.Q).asEquivalence))

/-- the inverse left-comma reindexing functor used to compare pointwise
left-derived diagrams before and after a shift. -/
@[stacks 05SU]
noncomputable def indexFunctor
    [HasShift D ℤ] [S.IsCompatibleWithShift ℤ] (X : D) (n : ℤ) :
    StructuredArrow (S.Q.obj (X⟦n⟧)) S.Q ⥤ StructuredArrow (S.Q.obj X) S.Q :=
  (forwardEquivalence (S := S) X n).inverse

/-- The left-comma reindexing equivalence in the direction used by pointwise limit
constructions.  Unlike `.symm`, its forward functor is definitionally
`indexFunctor`, which makes it suitable for transport APIs indexed by an
equivalence. -/
@[stacks 05SU]
noncomputable def indexEquivalence
    [HasShift D ℤ] [S.IsCompatibleWithShift ℤ] (X : D) (n : ℤ) :
    StructuredArrow (S.Q.obj (X⟦n⟧)) S.Q ≌ StructuredArrow (S.Q.obj X) S.Q :=
  Equivalence.mk
    (indexFunctor (S := S) X n)
    (forwardEquivalence (S := S) X n).functor
    (forwardEquivalence (S := S) X n).counitIso.symm
    (forwardEquivalence (S := S) X n).unitIso.symm

end Functor.LeftDerived.Value.Shift

end CategoryTheory
