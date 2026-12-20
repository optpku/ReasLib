/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolarSet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Volume of a based polar set

In a finite-dimensional real inner product space, `universalBarrierVolume Q x`
assigns to an interior point `x` the volume of the polar of the displacements
from `x` to points of `Q`. The definition evaluates Lebesgue measure normalized
by the inner product and converts the result to a real number with
`ENNReal.toReal`. This is the volume used in the universal barrier construction.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 5.
-/

open MeasureTheory

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For an interior point `x` of a set `Q` in a finite-dimensional real inner-product space,
`universalBarrierVolume Q x` is the normalized Lebesgue volume of the one-sided polar
`{s | ∀ y ∈ Q, inner ℝ s (y - x) ≤ 1}`, taken as a real number via `ENNReal.toReal`. -/
@[expose] public noncomputable def universalBarrierVolume (Q : Set E) (x : interior Q) : ℝ :=
  ((@Measure.toOuterMeasure E (borel E)
      (@volume E (@measureSpaceOfInnerProductSpace E _ _ _ (borel E)
        (@BorelSpace.mk E _ (borel E) rfl))))
    (polarSetAt Q (x : E))).toReal

/-- The real-valued volume of the polar of `Q` based at an interior point `x` is obtained by
evaluating the canonical inner-product-space measure on the Borel space at `polarSetAt Q x`
and applying `ENNReal.toReal`. -/
public theorem universalBarrierVolume_apply (Q : Set E) (x : interior Q) :
    universalBarrierVolume Q x =
      ((@Measure.toOuterMeasure E (borel E)
          (@volume E (@measureSpaceOfInnerProductSpace E _ _ _ (borel E)
            (@BorelSpace.mk E _ (borel E) rfl))))
        (polarSetAt Q (x : E))).toReal := rfl
