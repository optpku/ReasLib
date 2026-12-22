/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.InnerProductSpace.HilbertBasis
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.RankZero
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.Eigenfunction
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (TensorEigenIdx)

/-! # The covariant tensor eigenbasis in scalar L² -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis.HeatEquation

open Spectral
open Parabolic.TensorHeatEquation
open Parabolic.TensorSpectral (eigenvectorSmooth tensorResolventHilbertEigenbasisSigma)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def scalarEigenFunctionLp
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  smoothToLp (I := I) (M := M) g (scalarEigenFunction g i)

theorem scalarEigenFunctionLp_eq_tensorBasis
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    scalarEigenFunctionLp g i =
      tensor00ScalarL2Equiv g (eigenvectorSmooth g 0 0 i : TensorL2 0 0 g) := by
  exact (tensor00ScalarL2Equiv_toL2 g (eigenvectorSmooth g 0 0 i)).symm

/-- Scalar modes obtained by transporting the tensor eigenbasis through the
isometry for tensor type (0,0). No identification of the two index sets is needed. -/
def scalarTensorBasis (g : SmoothRiemannianMetric I M) :
    HilbertBasis (TensorEigenIdx g 0 0) ℝ (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
  (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 0)).map
    (tensor00ScalarL2Equiv g)

@[simp] theorem scalarTensorBasis_apply (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    scalarTensorBasis g i = scalarEigenFunctionLp g i := by
  rw [scalarTensorBasis, HilbertBasis.map_apply, scalarEigenFunctionLp_eq_tensorBasis,
    eigenvectorSmooth_eq_basis]

theorem ext_scalarEigenFunctionLp (g : SmoothRiemannianMetric I M)
    {x y : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (h : ∀ i, ⟪scalarEigenFunctionLp g i, x⟫_ℝ = ⟪scalarEigenFunctionLp g i, y⟫_ℝ) : x = y := by
  apply (scalarTensorBasis g).ext_inner
  simpa only [scalarTensorBasis_apply] using h

theorem inner_scalarEigenFunctionLp_equiv
    (g : SmoothRiemannianMetric I M) (u : TensorL2 0 0 g) (i : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g i, tensor00ScalarL2Equiv g u⟫_ℝ =
      tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 0) u i := by
  rw [scalarEigenFunctionLp_eq_tensorBasis, LinearIsometryEquiv.inner_map_map,
    eigenvectorSmooth_eq_basis, tensorL2Coeff_eq_inner]

theorem inner_scalarEigenFunctionLp_smooth
    (g : SmoothRiemannianMetric I M) (u : SmoothScalar g) (i : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g i, smoothToLp g u⟫_ℝ =
      tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 0)
        (SmoothCcTensor.toL2 (scalarCcLift g u)) i := by
  rw [← tensor00ScalarL2Equiv_scalarCcLift g u, inner_scalarEigenFunctionLp_equiv]

end DifferentialGeometry.Analysis.HeatEquation

end
