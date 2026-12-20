/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound
import Mathlib.Analysis.MeanInequalities

noncomputable section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

abbrev deTurckVectorFieldSection (g₁ g_bg : SmoothRiemannianMetric I M) :
    Π b : M, TangentSpace I b :=
  deTurckVFRaw g₁ g_bg

abbrev metricLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 :=
  connectionDifferenceLoweredCcDiff g₀ g₁ g_bg

abbrev deTurckVectorFieldCovector (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 1 :=
  deTurckVFFlat g₀ g₁ g_bg

abbrev deTurckVectorFieldCovariantDerivativeLoweredBase (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm g₀ g₁ g_bg

abbrev connectionDifferenceRaisedEndomorphism (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 :=
  connectionDifferenceRaisedSwapSlot0 g₀ g₁

abbrev deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm g₀ g₁ g_bg

abbrev deTurckVectorFieldCovariantDerivativeLowered (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  deTurckVectorFieldCovariantDerivativeEndomorphismBilin g₀ g₁ g_bg

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem metricLoweredConnectionDifference_eq_sub
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifference g₀ g₁ g_bg =
      metricLoweredConnectionDifferenceCoefficient g₀ g₁ - metricLoweredConnectionDifferenceCoefficient g₀ g_bg := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckVectorFieldCovector_eq_apply
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovector g₀ g₁ g_bg =
      operatorFieldApply g₀ 3 1 (pureTrace g₀ g₁ 1)
        (metricLoweredConnectionDifference g₀ g₁ g_bg) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deTurckVectorFieldCovariantDerivativeLowered_eq_add
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLowered g₀ g₁ g_bg =
      deTurckVectorFieldCovariantDerivativeLoweredBase g₀ g₁ g_bg + deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference g₀ g₁ g_bg := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deTurckVectorFieldCovariantDerivativeLoweredBase_eq_swap
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredBase g₀ g₁ g_bg =
      domDomCongrSection g₀ (Equiv.swap (0 : Fin 2) 1)
        (covGrad g₀ 0 1 (deTurckVectorFieldCovector g₀ g₁ g_bg)) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference_eq_apply
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference g₀ g₁ g_bg =
      operatorFieldApply g₀ 1 2 (connectionDifferenceRaisedEndomorphism g₀ g₁)
        (deTurckVectorFieldCovector g₀ g₁ g_bg) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckVectorFieldCovector_base_sub (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀ - deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg =
      operatorFieldApply (I := I) (M := M) g₀ 3 1 (pureTrace g₀ g₁ 1)
        (metricLoweredConnectionDifference (I := I) (M := M) g₀ g_bg g₀) := by
  simp only [deTurckVectorFieldCovector_eq_apply]
  rw [← operatorFieldApplication_sub_right]
  congr 1
  simp only [metricLoweredConnectionDifference_eq_sub]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma metricLoweredConnectionDifference_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3
        (metricLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x (m 0) (m 1)) (m 2) :=
  connectionDifferenceLoweredCcDiff_unitModel_apply g₀ g₁ g_bg x m

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckVectorFieldCovector_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
      g₀.inner x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) z :=
  deTurckVFFlat_unitModel_apply g₀ g₁ g_bg x z

omit [SigmaCompactSpace M] in
lemma deTurckVectorFieldCovariantDerivativeLoweredBase_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x ((![u, w] : Fin 2 → TangentSpace I x) i)) =
      g₀.inner x
        ((LeviCivita (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w) u :=
  deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm_unitModel_apply g₀ g₁ g_bg x u w

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2
        (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![u, w] : Fin 2 → TangentSpace I x) i)) =
      g₀.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w) u :=
  deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm_unitModel_apply g₀ g₁ g_bg x u w

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma cotangentToDual_cometricRaiseSlot0
    (g₀ : SmoothRiemannianMetric I M) (A : SmoothCcTensor g₀ 0 2) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 A).toSection x) om) w =
      unitModel (I := I) (M := M) g₀ 2 A x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![inverseMetricSharpFib (I := I) g₀ x om, w] :
            Fin 2 → TangentSpace I x) i)) :=
  cotangentToDual_cometricRaiseSlot0_apply g₀ A x om w

omit [SigmaCompactSpace M] in
theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) :=
  deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise g₀ g₁ g_bg

end DifferentialGeometry.Integral.Connection

end
