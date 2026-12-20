/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import ReasLib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Ext from the Hom complex of an injective resolution

Fix an object of an abelian category as the source of the covariant additive
Hom functor. Given an injective resolution of a target object, the degree-`n`
cohomology of the Hom complex from the source concentrated in degree zero to
that resolution is isomorphic, as an abelian group, to `Ext` in degree `n`.
-/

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
