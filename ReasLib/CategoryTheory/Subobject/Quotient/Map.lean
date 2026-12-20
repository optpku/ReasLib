/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Subobject Quotients

This leaf provides the common construction of a morphism `Y / X ⟶ Y' / X'` from an ambient
morphism which preserves both the numerator and denominator subobjects.  The underlying quotient
objects remain the canonical cokernels of the corresponding inclusions; this module adds only
the high-level constructor and its projection-level specification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Subobject.Quotient

variable [HasZeroMorphisms C] [HasCokernels C]

/-- Construct a map of subobject quotients from an explicit commutative square between their
denominator and numerator representatives.  Keeping both restricted maps as data prevents the
quotient morphism from choosing them through an existential factorization proof. -/
@[stacks 012M "subobject quotient map from an explicit square"]
noncomputable def map {A B : C} {X Y : Subobject A} {X' Y' : Subobject B}
    {hXY : X ≤ Y} {hX'Y' : X' ≤ Y'}
    (denominator : (X : C) ⟶ (X' : C)) (numerator : (Y : C) ⟶ (Y' : C))
    (h_comm : Subobject.ofLE X Y hXY ≫ numerator =
      denominator ≫ Subobject.ofLE X' Y' hX'Y') :
    cokernel (Subobject.ofLE X Y hXY) ⟶ cokernel (Subobject.ofLE X' Y' hX'Y') :=
  cokernel.map
    (Subobject.ofLE X Y hXY) (Subobject.ofLE X' Y' hX'Y')
    denominator numerator h_comm

/-- A morphism between quotient cokernels is induced by a map between their numerator
subobjects when it commutes with the canonical quotient projections. -/
@[stacks 012M "induced subobject quotient map"]
def IsInduced {A B : C} {X Y : Subobject A} {X' Y' : Subobject B}
    {hXY : X ≤ Y} {hX'Y' : X' ≤ Y'} (q : (Y : C) ⟶ (Y' : C))
    (g : cokernel (Subobject.ofLE X Y hXY) ⟶ cokernel (Subobject.ofLE X' Y' hX'Y')) : Prop :=
  cokernel.π (Subobject.ofLE X Y hXY) ≫ g = q ≫ cokernel.π (Subobject.ofLE X' Y' hX'Y')

namespace IsInduced

end IsInduced

/-! ## Reusable API checks -/

end Subobject.Quotient

end CategoryTheory
