/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.SpatialForceIntegrability

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates (chartCoordCLM)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

noncomputable def lChartPositionDerivativeRepresentative
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E) (r : Real) :
    E →L[Real] Real :=
  ∑ i : Fin (Module.finrank Real E),
    (inner Real
        (((1 / 2 : Real) •
          (fderiv Real (chartGramOp (I := I) S.family p)
            (T - (a + r) ^ 2, u.toFun r))
            (0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) (q r))
        (q r) +
      2 * (a + r) ^ 2 *
        chartScalCov (I := I) S p (T - (a + r) ^ 2, u.toFun r)
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)) •
      chartCoordCLM E i

noncomputable def lChartForceRepresentative
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E) (r : Real) : E :=
  (lChartPositionDerivativeRepresentative (I := I) S T a p u q r).adjoint 1

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lChartSpatialForceRepresentative_eq_lChartForceRepresentative
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E) (r : Real)
    (ht : T - (a + r) ^ 2 ∈ D.regular)
    (hx : u.toFun r ∈ interior (extChartAt I p).target) :
    lChartSpatialForceRepresentative S T a p u q r =
      lChartForceRepresentative S T a p u q r := by
  have hG := chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p ht hx
  have hR := chartScalCov_eq S hS p ht hx
  unfold lChartSpatialForceRepresentative lChartForceRepresentative
  congr 2
  unfold lChartPositionDerivativeRepresentative
  apply Finset.sum_congr rfl
  intro i _
  rw [hG, hR]
  rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem continuousOn_lChartForceRepresentative
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hq : ContinuousOn q (Icc (0 : Real) L)) :
    ContinuousOn (lChartForceRepresentative (I := I) S T a p u q)
      (Icc (0 : Real) L) := by
  obtain ⟨hG, hSc⟩ := continuousOn_lChart_spatial_derivatives S hS p
  apply (continuousOn_lChartSpatialForceRepresentative S T a p u q
    hreg hG hSc hchart hq).congr
  intro r hr
  exact (lChartSpatialForceRepresentative_eq_lChartForceRepresentative
    S hS T a p u q r (hreg r hr) (hchart hr)).symm

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem lChartForce_ae_eq_lChartForceRepresentative
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (q : Real → E)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target))
    (hq : u.deriv =ᵐ[timeMeasure L] q) :
    lChartForce (I := I) S T a p u =ᵐ[timeMeasure L]
      lChartForceRepresentative (I := I) S T a p u q := by
  refine (lChartForce_ae_eq_lChartSpatialForceRepresentative S hS T a p u q
    (fun r hr => hreg r ⟨hr.1.le, hr.2.le⟩) hchart hq).trans ?_
  change _ =ᵐ[volume.restrict (Icc (0 : Real) L)] _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact lChartSpatialForceRepresentative_eq_lChartForceRepresentative
    S hS T a p u q r (hreg r hr) (hchart hr)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
