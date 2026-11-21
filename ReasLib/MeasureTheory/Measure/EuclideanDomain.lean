module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Sets.Opens

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The restricted volume measure on an open domain `Ω ⊆ ℝ^d`. -/
@[expose]
def domainMeasure (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  (MeasureTheory.Measure.euclideanHausdorffMeasure d :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- The defining restricted-volume formula for `domainMeasure`. -/
theorem domainMeasure_def (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    domainMeasure Ω =
      (MeasureTheory.Measure.euclideanHausdorffMeasure d :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

end VariationalRegularization
