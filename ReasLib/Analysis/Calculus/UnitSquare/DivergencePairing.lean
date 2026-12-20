/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.UnitSquare
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Divergence pairing on the unit square

This module uses volume restricted to the square to form the `L¹` class of an
integrable function. It pairs that class with a unit-square test field by
integrating the product of its representative and the field's divergence, first
in the second coordinate and then in the first.
-/

public section

noncomputable section

namespace VariationalRegularization

/-- The canonical `L¹` carrier on the unit square `[0,1] × [0,1]`. -/
abbrev UnitSquareL1 := MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict unitSquare)

/-- The canonical `L¹` representative of an integrable function on the unit
square. -/
@[expose]
def unitSquareToL1
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare) : UnitSquareL1 :=
  hf.toL1 f

/-- The unit-square `L¹` class of `f` is the class constructed from its
integrability with respect to volume restricted to the square. -/
theorem unitSquareToL1_def
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare) :
    unitSquareToL1 f hf = hf.toL1 f := rfl

/-- The unit-square divergence pairing `∫_[0,1]^2 f · div v` against an
admissible test field, expressed on the canonical unit-square `L¹` carrier. -/
@[expose]
def unitSquareL1DivergencePairing
    (f : UnitSquareL1)
    (v : UnitSquareTestField) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) * unitSquareDivergence v (x, y)

/-- The divergence pairing of an `L¹` function with a test field integrates the
product of the representative of `f` and the divergence of `v`, first in
`y` and then in `x` over `[0,1]`. -/
theorem unitSquareL1DivergencePairing_def
    (f : UnitSquareL1)
    (v : UnitSquareTestField) :
    unitSquareL1DivergencePairing f v =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) * unitSquareDivergence v (x, y) := rfl

/-- The unit-square divergence pairing `∫_[0,1]^2 f · div v` against an
admissible test field, for an `f` that is integrable on `[0,1] × [0,1]`. The
integrability witness is used through the canonical unit-square `L¹`
representative `unitSquareToL1 f hf`. -/
@[expose]
def unitSquareDivergencePairing
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare)
    (v : UnitSquareTestField) : ℝ :=
  unitSquareL1DivergencePairing (unitSquareToL1 f hf) v

/-- The divergence pairing of an integrable function `f` with `v` equals the
pairing of its unit-square `L¹` representative with `v`. -/
theorem unitSquareDivergencePairing_def
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare)
    (v : UnitSquareTestField) :
    unitSquareDivergencePairing f hf v =
      unitSquareL1DivergencePairing (unitSquareToL1 f hf) v := rfl

/-- The divergence pairing of an integrable function `f` with `v` integrates the
product of the canonical unit-square `L¹` representative of `f` and the
divergence of `v`, first in `y` and then in `x` over `[0,1]`. -/
theorem unitSquareDivergencePairing_integral_def
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare)
    (v : UnitSquareTestField) :
    unitSquareDivergencePairing f hf v =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (unitSquareToL1 f hf) (x, y) * unitSquareDivergence v (x, y) := rfl

end VariationalRegularization
