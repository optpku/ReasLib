/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Costructured arrows along fully faithful functors

A fully faithful functor identifies costructured arrows ending at an object in its image with
the corresponding slice category in its source.  This owner is independent of presheaves and
categories of elements.
-/

@[expose] public section

universe vD uD vC uC

namespace CategoryTheory.CostructuredArrow

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- A fully faithful functor identifies costructured arrows ending at `F.obj X` with the slice
category over `X` in its source. -/
@[stacks 0044 "fully faithful costructured-arrow equivalence"]
noncomputable def overEquivalence.ofFullyFaithful
    (F : C ⥤ D) [F.Full] [F.Faithful] (X : C) :
    CostructuredArrow F (F.obj X) ≌ Over X :=
  (CostructuredArrow.post (𝟭 C) F X).asEquivalence.symm

namespace overEquivalence.ofFullyFaithful

variable (F : C ⥤ D) [F.Full] [F.Faithful]

/-- The canonical comparison from the source of a costructured arrow to the source selected by
the fully-faithful inverse equivalence. -/
noncomputable def functor.obj.leftIso (X : C)
    (a : CostructuredArrow F (F.obj X)) :
    a.left ≅ ((overEquivalence.ofFullyFaithful F X).functor.obj a).left :=
  Comma.leftIso ((overEquivalence.ofFullyFaithful F X).unitIso.app a)

end overEquivalence.ofFullyFaithful

end CategoryTheory.CostructuredArrow
