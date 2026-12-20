/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PointwiseInner.DualMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.Basic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Matrix MeasureTheory
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGram_posDef
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    (lSourceGram S T x).PosDef := by
  rw [lSourceGram, DifferentialGeometry.TensorMetric.matrix_inner_chartModelBasis]
  exact DifferentialGeometry.TensorMetric.gramMatrixAt_posDef (S.base.metric T) x

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGram_quadraticForm
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (Z : E) :
    inner Real (toEuclidean Z)
        (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
          (𝕜 := Real) (lSourceGram S T x) (toEuclidean Z)) =
      (S.base.metric T).inner x Z Z := by
  rw [lSourceGram, DifferentialGeometry.TensorMetric.matrix_inner_chartModelBasis]
  exact DifferentialGeometry.TensorMetric.inner_gramMatrixAt (S.base.metric T) x Z Z

noncomputable def lSourceGaussian
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (Z : E) : Real :=
  ((Real.pi : Real) ^
      ((Module.finrank Real E : Real) / 2))⁻¹ *
    lSourceDensity S T x *
    Real.exp (-inner Real (toEuclidean Z)
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank Real E))
        (𝕜 := Real) (lSourceGram S T x) (toEuclidean Z)))

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_eq_metric_norm
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) (Z : E) :
    lSourceGaussian S T x Z =
      ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        lSourceDensity S T x *
        Real.exp (-(S.base.metric T).inner x Z Z) := by
  rw [lSourceGaussian, lSourceGram_quadraticForm]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem lSourceGaussian_mass
    (S : SolutionOn (I := I) (M := M) D) (T : Real) (x : M) :
    ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
      ∂(modelHaar (E := E)) = 1 := by
  let A := lSourceGram S T x
  have h := (measurePreserving_toEuclidean_modelHaar (E := E)).lintegral_comp_emb
    (toEuclidean (E := E)).toHomeomorph.measurableEmbedding
    (fun y ↦ ENNReal.ofReal
      (((Real.pi : ℝ) ^ (Fintype.card (Fin (Module.finrank ℝ E)) / 2 : ℝ))⁻¹ *
        Real.sqrt A.det * Real.exp (-inner ℝ y (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y))))
  have hmass := h.trans (gaussSPD_lintegral A (lSourceGram_posDef S T x))
  rw [Fintype.card_fin] at hmass
  exact hmass

end DifferentialGeometry.PDE.RicciFlow.Perelman
