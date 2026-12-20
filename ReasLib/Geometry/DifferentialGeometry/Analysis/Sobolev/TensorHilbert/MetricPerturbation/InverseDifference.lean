/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.SymmetricRaiseEndomorphism

/-! # Differences of inverse metric coefficients

Changing a metric in one tensor slot reverses composition. The difference
of two inverse metrics therefore factors through a single raised variation,
with the two metric comparisons on opposite sides. The factorisation
holds in every covariant rank.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option backward.isDefEq.respectTransparency false in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem symmRaiseEndo_eq_metricComparisonDifference
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm g₀ T y v w) :
    symmRaiseEndo g₀ T =
      metricComparisonDifferenceEndomorphismField g₁ g₀ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply (metricFlatMap g₀ x).injective
  ext w
  rw [metricFlatMap_apply, metricFlatMap_apply]
  rw [symmRaiseEndo_apply, inner_symmRaiseEndo]
  rw [show metricComparisonDifferenceEndomorphismField g₁ g₀ x =
      metricComparisonDifferenceEndomorphism g₁ g₀ x from rfl]
  rw [inner_g1_metricComparisonDifferenceEndomorphism g₁ g₀ x v w]
  rw [htie x v w]
  ring

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem symmRaiseEndo_sub (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    symmRaiseEndo g (T - U) = symmRaiseEndo g T - symmRaiseEndo g U := by
  rw [eq_sub_iff_add_eq, ← symmRaiseEndo_add, sub_add_cancel]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricComparisonEndomorphismField_sub (a b c d : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField a b - metricComparisonEndomorphismField c d =
      metricComparisonDifferenceEndomorphismField a b -
        metricComparisonDifferenceEndomorphismField c d := by
  rw [metricComparisonEndomorphismField_eq_diff_add_self a b a,
    metricComparisonEndomorphismField_eq_diff_add_self c d a, add_sub_add_right_eq_sub]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricComparisonEndomorphismField_sub_reverse
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm g U y v w) :
    metricComparisonEndomorphismField gT g - metricComparisonEndomorphismField gU g =
      symmRaiseEndo g (T - U) := by
  rw [metricComparisonEndomorphismField_sub, symmRaiseEndo_sub,
    symmRaiseEndo_eq_metricComparisonDifference g gT T hTtie,
    symmRaiseEndo_eq_metricComparisonDifference g gU U hUtie]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricComparisonEndomorphism_sub
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm g U y v w) (x : M) :
    metricComparisonEndomorphism g gT x - metricComparisonEndomorphism g gU x =
      -((metricComparisonEndomorphism g gT x).comp
        ((symmRaiseEndo g (T - U) x).comp (metricComparisonEndomorphism g gU x))) := by
  rw [← metricComparisonEndomorphismField_sub_reverse g gT gU T U hTtie hUtie,
    ContMDiffSection.coe_sub, Pi.sub_apply,
    metricComparisonEndomorphismField_apply, metricComparisonEndomorphismField_apply,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
    metricComparisonEndomorphism_comp, metricComparisonEndomorphism_comp,
    metricComparisonEndomorphism_self, metricComparisonEndomorphism_self,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, neg_sub]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem slotInsertEndoCc_metricComparison_sub (s : ℕ)
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm g U y v w) :
    slotInsertEndoCc g s (metricComparisonEndomorphismField g gT) -
        slotInsertEndoCc g s (metricComparisonEndomorphismField g gU) =
      -ccOperatorFieldComp g (s + 1) (s + 1) (s + 1)
        (slotInsertEndoCc g s (metricComparisonEndomorphismField g gU))
        (ccOperatorFieldComp g (s + 1) (s + 1) (s + 1)
          (slotInsertEndoCc g s (symmRaiseEndo g (T - U)))
          (slotInsertEndoCc g s (metricComparisonEndomorphismField g gT))) := by
  rw [← slotInsertEndoCc_sub]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
    operatorFieldComposition_toSection, slotInsertEndoCc_toSection, ContMDiffSection.coe_sub,
    Pi.sub_apply, metricComparisonEndomorphismField_apply, slotInsertFib_comp]
  rw [metricComparisonEndomorphism_sub g gT gU T U hTtie hUtie,
    ← neg_one_smul ℝ, slotInsertEndomorphism_smul_left, neg_one_smul, ContinuousLinearMap.comp_assoc]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem slotInsertEndoCc_sub_eq_inverseMetricDifferenceSlotCoefficient_sub
    (g a b : SmoothRiemannianMetric I M) :
    slotInsertEndoCc g 1 (metricComparisonEndomorphismField g a) -
        slotInsertEndoCc g 1 (metricComparisonEndomorphismField g b) =
      inverseMetricDifferenceSlotCoefficient g a - inverseMetricDifferenceSlotCoefficient g b := by
  rw [inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc,
    inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc, ← slotInsertEndoCc_sub,
    ← slotInsertEndoCc_sub, metricComparisonEndomorphismField_sub]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem inverseMetricDifferenceSlotCoefficient_sub
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm g U y v w) :
    inverseMetricDifferenceSlotCoefficient g gT -
        inverseMetricDifferenceSlotCoefficient g gU =
      -ccOperatorFieldComp g 2 2 2
        (slotInsertEndoCc g 1
          (metricComparisonEndomorphismField g gU))
        (ccOperatorFieldComp g 2 2 2
          (slotInsertEndoCc g 1
            (symmRaiseEndo g (T - U)))
          (slotInsertEndoCc g 1
            (metricComparisonEndomorphismField g gT))) := by
  rw [← slotInsertEndoCc_sub_eq_inverseMetricDifferenceSlotCoefficient_sub,
    slotInsertEndoCc_metricComparison_sub 1 g gT gU T U hTtie hUtie]

end DifferentialGeometry.Analysis.Sobolev

end
