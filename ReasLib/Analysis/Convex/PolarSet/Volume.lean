module

public import ReasLib.Analysis.Convex.PolarSet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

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
