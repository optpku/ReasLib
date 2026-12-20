/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Sobolev functions on a compact interval

`SobolevW12 H T` pairs a continuous map on `[0,T]` with an
`L²` derivative class. A representative of that class must reconstruct
the map from its left endpoint value by interval integration.

For a real inner product target, the scalar product is the sum of the
`L²` pairings of the continuous maps and their derivative classes.
The integral formulas express it as the sum of the integrals of the
corresponding pointwise inner products.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped MeasureTheory

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H]

/-- An `L²([0,T]; H)` class is a derivative witness for `x` if it has a square-integrable
representative whose clamped interval integral reconstructs `x` from its value at zero. -/
def HasL2DerivativeOnIcc [NormedSpace ℝ H] (T : Set.Ioi (0 : ℝ))
    (x : Set.Icc (0 : ℝ) (T : ℝ) → H)
    (x' : Lp H 2 (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Set.Icc (0 : ℝ) (T : ℝ)))) : Prop :=
  ∃ g : Set.Icc (0 : ℝ) (T : ℝ) → H,
    ∃ hg : MemLp g 2 (Measure.comap Subtype.val (volume : Measure ℝ)),
      hg.toLp g = x' ∧
        ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
          x t = x ⟨0, ⟨le_rfl, le_of_lt T.2⟩⟩ +
            ∫ s in 0..(t : ℝ), Set.IccExtend (le_of_lt T.2) g s

/-- `W^{1,2}([0,T]; H)` consists of a continuous function on `[0,T]` and an
`L²([0,T]; H)` derivative class with a representative satisfying the integral criterion. -/
structure SobolevW12 (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : Set.Ioi (0 : ℝ)) where
  toContinuousMap : C(Set.Icc (0 : ℝ) (T : ℝ), H)
  deriv : Lp H 2 (Measure.comap Subtype.val (volume : Measure ℝ) :
    Measure (Set.Icc (0 : ℝ) (T : ℝ)))
  hasL2DerivativeOnIcc : HasL2DerivativeOnIcc T toContinuousMap deriv

namespace SobolevW12

variable {T : Set.Ioi (0 : ℝ)}

/-- The closed interval `[0,T]` has finite Lebesgue measure. -/
private theorem isFiniteMeasure_Icc (T : Set.Ioi (0 : ℝ)) :
    IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Set.Icc (0 : ℝ) (T : ℝ))) := by
  refine ⟨?_⟩
  rw [← Measure.Subtype.volume_def,
    Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

section NormedSpace

variable [NormedSpace ℝ H]

/-- The canonical `L²([0,T]; H)` class of the continuous part of a Sobolev function. -/
abbrev toLp (x : SobolevW12 H T) :
    Lp H 2 (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Set.Icc (0 : ℝ) (T : ℝ))) :=
  @ContinuousMap.toLp _ _ _ 2 _ _ _ _ _ _ (by exact isFiniteMeasure_Icc T) ℝ _ _ _ _
    x.toContinuousMap

/-- Some representative of the derivative class reconstructs the continuous function from
its left-endpoint value by interval integration. -/
theorem exists_eq_leftEndpoint_add_intervalIntegral (x : SobolevW12 H T) :
    ∃ g : Set.Icc (0 : ℝ) (T : ℝ) → H,
      ∃ hg : MemLp g 2 (Measure.comap Subtype.val (volume : Measure ℝ)),
        hg.toLp g = x.deriv ∧
          ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
            x.toContinuousMap t = x.toContinuousMap ⟨0, ⟨le_rfl, le_of_lt T.2⟩⟩ +
              ∫ s in 0..(t : ℝ), Set.IccExtend (le_of_lt T.2) g s := by
  simpa [HasL2DerivativeOnIcc] using x.hasL2DerivativeOnIcc

end NormedSpace

variable [InnerProductSpace ℝ H]

/-- The real inner-product operation on `W^{1,2}([0,T]; H)` obtained by adding the
`L²` inner products of the continuous parts and the derivative classes. -/
@[implicit_reducible]
def innerForm : Inner ℝ (SobolevW12 H T) where
  inner x y := Inner.inner ℝ x.toLp y.toLp + Inner.inner ℝ x.deriv y.deriv

/-- The real scalar product of two Sobolev functions, given by the sum of the
`L²` pairings of their continuous parts and derivative classes. -/
def inner (x y : SobolevW12 H T) : ℝ :=
  @Inner.inner ℝ (SobolevW12 H T) innerForm x y

/-- The Sobolev scalar product is the sum of the canonical `L²` inner products of the
continuous parts and the derivative classes. -/
theorem inner_eq_L2_inner_add_L2_inner (x y : SobolevW12 H T) :
    x.inner y = Inner.inner ℝ x.toLp y.toLp + Inner.inner ℝ x.deriv y.deriv :=
  rfl

/-- The continuous parts contribute the integral of their pointwise inner product
over `[0,T]` to the Sobolev scalar product. -/
theorem inner_eq_integral_add_L2_inner (x y : SobolevW12 H T) :
    x.inner y =
      (∫ t : Set.Icc (0 : ℝ) (T : ℝ), Inner.inner ℝ (x.toContinuousMap t)
        (y.toContinuousMap t) ∂(Measure.comap Subtype.val (volume : Measure ℝ))) +
        Inner.inner ℝ x.deriv y.deriv := by
  rw [inner_eq_L2_inner_add_L2_inner, L2.inner_def]
  congr 1
  apply MeasureTheory.integral_congr_ae
  have hx :
      (x.toLp : Set.Icc (0 : ℝ) (T : ℝ) → H) =ᵐ[Measure.comap Subtype.val volume]
        x.toContinuousMap :=
    AEEqFun.coeFn_mk x.toContinuousMap _
  have hy :
      (y.toLp : Set.Icc (0 : ℝ) (T : ℝ) → H) =ᵐ[Measure.comap Subtype.val volume]
        y.toContinuousMap :=
    AEEqFun.coeFn_mk y.toContinuousMap _
  filter_upwards [hx, hy] with t hxt hyt
  simpa using congrArg₂ (Inner.inner ℝ) hxt hyt

/-- The Sobolev scalar product is the sum of the pointwise inner-product integrals of the
continuous parts and of the derivative classes. -/
theorem inner_eq_integral_add_derivative (x y : SobolevW12 H T) :
    x.inner y =
      (∫ t : Set.Icc (0 : ℝ) (T : ℝ), Inner.inner ℝ (x.toContinuousMap t)
        (y.toContinuousMap t) ∂(Measure.comap Subtype.val (volume : Measure ℝ))) +
        ∫ t : Set.Icc (0 : ℝ) (T : ℝ), Inner.inner ℝ (x.deriv t) (y.deriv t)
          ∂(Measure.comap Subtype.val (volume : Measure ℝ)) := by
  rw [inner_eq_integral_add_L2_inner, L2.inner_def]

end SobolevW12
