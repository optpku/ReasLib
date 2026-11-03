/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite ComplexShape
noncomputable section
universe v u

namespace ActualHomDerivedExt
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
variable (A : C) {F : C} (I : InjectiveResolution F)

/-- The covariant additive Hom functor with the specified source object. -/
abbrev homFunctor : C ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op A)

/-- The standard resolution Hom-complex comparison evaluates cocycle classes as Ext classes. -/
def classExtIso (n : ℕ) :
    AddCommGrpCat.of (CochainComplex.HomComplex.CohomologyClass
      ((CochainComplex.singleFunctor C 0).obj A) I.cochainComplex (n : ℤ)) ≅
      AddCommGrpCat.of (Ext A F n) :=
  (I.extAddEquivCohomologyClass (X := A) (n := n)).symm.toAddCommGrpIso

variable [HasInjectiveResolutions C]

end ActualHomDerivedExt
