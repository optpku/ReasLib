/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Linear Triangulated Equivalences

This leaf owns the data of an equivalence between `R`-linear pretriangulated
categories together with its shift, triangulated, and linear structures.  The
structures are retained for both quasi-inverse functors, so downstream users
can explicitly select the data carried by either direction.
-/

open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe uR uDA uDB uDC vDA vDB vDC

namespace CategoryTheory

namespace RLinear

section

variable (R : Type uR) [CommRing R]
variable (DA : Type uDA) (DB : Type uDB)
variable [Category.{vDA} DA] [Category.{vDB} DB]
variable [HasZeroObject DA] [HasZeroObject DB]
variable [Preadditive DA] [Preadditive DB]
variable [Linear R DA] [Linear R DB]
variable [HasShift DA ℤ] [HasShift DB ℤ]
variable [∀ n : ℤ, (shiftFunctor DA n).Additive]
variable [∀ n : ℤ, (shiftFunctor DB n).Additive]
variable [Pretriangulated DA] [Pretriangulated DB]

/-- An `R`-linear equivalence of pretriangulated categories, including the
shift, triangulated, and linear structures for both quasi-inverse functors. -/
@[stacks 09SC "linear triangulated equivalence"]
structure TriangulatedEquivalence where
  /-- The underlying equivalence of categories. -/
  toEquivalence : DA ≌ DB
  /-- Shift compatibility of the forward functor. -/
  functor_commShift : toEquivalence.functor.CommShift ℤ
  /-- Shift compatibility of the inverse functor. -/
  inverse_commShift : toEquivalence.inverse.CommShift ℤ
  /-- Triangulatedness of the forward functor. -/
  functor_isTriangulated : toEquivalence.functor.IsTriangulated
  /-- Triangulatedness of the inverse functor. -/
  inverse_isTriangulated : toEquivalence.inverse.IsTriangulated
  /-- `R`-linearity of the forward functor. -/
  functor_linear : toEquivalence.functor.Linear R
  /-- `R`-linearity of the inverse functor. -/
  inverse_linear : toEquivalence.inverse.Linear R

end

namespace TriangulatedEquivalence

variable (R : Type uR) [CommRing R]
variable {DA : Type uDA} {DB : Type uDB}
variable [Category.{vDA} DA] [Category.{vDB} DB]
variable [HasZeroObject DA] [HasZeroObject DB]
variable [Preadditive DA] [Preadditive DB]
variable [Linear R DA] [Linear R DB]
variable [HasShift DA ℤ] [HasShift DB ℤ]
variable [∀ n : ℤ, (shiftFunctor DA n).Additive]
variable [∀ n : ℤ, (shiftFunctor DB n).Additive]
variable [Pretriangulated DA] [Pretriangulated DB]

/-- The forward functor underlying an `RLinear.TriangulatedEquivalence`. -/
abbrev functor (e : TriangulatedEquivalence R DA DB) : DA ⥤ DB :=
  e.toEquivalence.functor

/-- The inverse functor underlying an `RLinear.TriangulatedEquivalence`. -/
abbrev inverse (e : TriangulatedEquivalence R DA DB) : DB ⥤ DA :=
  e.toEquivalence.inverse

/-- Bundle an equivalence when the required structures on both quasi-inverse
functors are already available through typeclass search. -/
def ofEquivalence (e : DA ≌ DB)
    [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ]
    [e.functor.IsTriangulated] [e.inverse.IsTriangulated]
    [e.functor.Linear R] [e.inverse.Linear R] :
    TriangulatedEquivalence R DA DB where
  toEquivalence := e
  functor_commShift := inferInstance
  inverse_commShift := inferInstance
  functor_isTriangulated := inferInstance
  inverse_isTriangulated := inferInstance
  functor_linear := inferInstance
  inverse_linear := inferInstance

/- The adjunction-based constructor below is intentionally the canonical owner for equivalences
whose right adjoint is mathematically meaningful (for example, derived tensor--Hom pairs). -/

/- The projections below are kept as named rewrite points for downstream functor calculations. -/

/- The inverse projection is equally important because it preserves the chosen right adjoint. -/

/-- Reverse a linear triangulated equivalence. -/
@[symm]
def symm (e : TriangulatedEquivalence R DA DB) :
    TriangulatedEquivalence R DB DA where
  toEquivalence := e.toEquivalence.symm
  functor_commShift := e.inverse_commShift
  inverse_commShift := e.functor_commShift
  functor_isTriangulated := e.inverse_isTriangulated
  inverse_isTriangulated := e.functor_isTriangulated
  functor_linear := e.inverse_linear
  inverse_linear := e.functor_linear

variable {DC : Type uDC} [Category.{vDC} DC]
variable [HasZeroObject DC] [Preadditive DC] [Linear R DC]
variable [HasShift DC ℤ] [∀ n : ℤ, (shiftFunctor DC n).Additive]
variable [Pretriangulated DC]

end TriangulatedEquivalence

end RLinear

end CategoryTheory
