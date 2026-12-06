/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang, ReasBook Team
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Sets.Opens

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity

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

/-- The domain measure on the whole Euclidean space equals Euclidean volume. -/
@[simp] lemma domainMeasure_top_eq_volume :
    domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) = MeasureTheory.volume := by
  simp [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- The restricted domain measure `domainMeasure Ω`
is finite on compact sets because it is a restriction of the Euclidean
Hausdorff measure. -/
instance domainMeasure_isFiniteMeasureOnCompacts
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    MeasureTheory.IsFiniteMeasureOnCompacts (domainMeasure Ω) := by
  -- Unfold `domainMeasure` once so the standard `restrict` instance applies.
  simpa [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (inferInstance :
      MeasureTheory.IsFiniteMeasureOnCompacts
        ((MeasureTheory.MeasureSpace.volume :
            MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- An integrable nonnegative density on `Ω` has a
compact core inside `Ω` that captures all but an arbitrarily small tail
integral. -/
lemma exists_compact_tail_integral_lt
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : MeasureTheory.Integrable h (domainMeasure Ω))
    (h_nonneg : ∀ x, 0 ≤ h x)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsCompact K ∧
      ∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω < ε := by
  let ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    (domainMeasure Ω).withDensity fun x ↦ ENNReal.ofReal (h x)
  have hν_finite : MeasureTheory.IsFiniteMeasure ν := by
    -- The weighted measure is finite because `h` is integrable.
    simpa [ν] using MeasureTheory.isFiniteMeasure_withDensity_ofReal hInt.hasFiniteIntegral
  have hΩ_meas : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin d))) := Ω.2.measurableSet
  obtain ⟨K, hK_subset, hK_compact, _hK_closed, hK_tail⟩ :=
    hΩ_meas.exists_isCompact_isClosed_sdiff_lt
      (μ := ν)
      (by simp)
      (ε := ENNReal.ofReal ε)
      (by positivity)
  refine ⟨K, hK_subset, hK_compact, ?_⟩
  have h_nonneg_ae :
      0 ≤ᵐ[domainMeasure Ω] fun x ↦ h x :=
    Filter.Eventually.of_forall h_nonneg
  have hInt_restrict :
      MeasureTheory.Integrable h
        ((domainMeasure Ω).restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K)) := by
    -- Restrict the original integrable density to the tail region.
    exact hInt.restrict
  have h_tail_eq :
      ENNReal.ofReal
          (∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω) =
        ν (((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K)) := by
    -- Convert the tail integral to the weighted-measure mass of the same set.
    rw [MeasureTheory.withDensity_apply _ ((show
      MeasurableSet (((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K)) from
        hΩ_meas.diff hK_compact.isClosed.measurableSet))]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_restrict
      (MeasureTheory.ae_restrict_of_ae h_nonneg_ae)
  have h_tail_lt_ennreal :
      ENNReal.ofReal
          (∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω) <
        ENNReal.ofReal ε := by
    -- The compact approximation for the weighted measure is exactly the desired tail bound.
    simpa [h_tail_eq, ν] using hK_tail
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h_tail_lt_ennreal

end VariationalRegularization
