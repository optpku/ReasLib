/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Sets.Opens

/-!
# Volume on open Euclidean domains

For an open subset of `ℝ^d`, `VariationalRegularization.domainMeasure`
is the restriction of the `d`-dimensional Euclidean Hausdorff measure to
that subset. The measure lives on the ambient Euclidean space.
-/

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
