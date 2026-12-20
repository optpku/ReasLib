/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# Transported normalized Moore cochains

This leaf transports the simplicial normalized Moore equivalence and its canonical retract across
opposites. It does not depend on the quotient presentation of normalized cochains.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace normalizedMooreCochainComplex

/-- The transported Dold--Kan equivalence before comparison with the quotient-defined normalized
cochain complex. -/
@[stacks 019I "transported cosimplicial Dold-Kan equivalence"]
noncomputable def equivalence : CosimplicialObject A ≌ CochainComplex A ℕ :=
  (((cosimplicialSimplicialEquiv A).trans
      (Abelian.DoldKan.equivalence : SimplicialObject Aᵒᵖ ≌ ChainComplex Aᵒᵖ ℕ)).rightOp).trans
    (HomologicalComplex.unopEquivalence A (ComplexShape.down ℕ))

/-- The functor of the transported Dold--Kan equivalence. -/
@[stacks 019I "transported normalized cochain functor"]
abbrev functor : CosimplicialObject A ⥤ CochainComplex A ℕ := equivalence.functor

end normalizedMooreCochainComplex

/-- The transported normalized Moore cochain complex of a cosimplicial object. -/
@[stacks 019I "transported normalized Moore cochain complex"]
abbrev normalizedMooreCochainComplex (U : CosimplicialObject A) : CochainComplex A ℕ :=
  normalizedMooreCochainComplex.functor.obj U

namespace normalizedMooreCochainComplex

namespace opposite

/-- The transported normalized Moore inclusion into the opposite model of the alternating
coface complex. -/
@[stacks 019I "transported normalized inclusion in the opposite model"]
def ι (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ⟶ DoldKan.alternatingCoface.opposite.complex.obj U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((PInftyToNormalizedMooreComplex U.op).op)

/-- The projection from the opposite-simplicial alternating complex onto the transported
normalized Moore model. -/
@[stacks 019I "transported normalized projection in the opposite model"]
def π (U : CosimplicialObject A) :
    DoldKan.alternatingCoface.opposite.complex.obj U ⟶ normalizedMooreCochainComplex U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((inclusionOfMooreComplexMap U.op).op)

end opposite

namespace ι

end ι

namespace π

end π

end normalizedMooreCochainComplex

end CategoryTheory.CosimplicialObject
