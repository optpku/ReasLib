/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Laplacian.RankZero
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.RankZero
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def scalarScaleLap (g : SmoothRiemannianMetric I M) :
    TensorHs (I := I) (M := M) g 0 0 2 →L[ℝ]
      TensorHs (I := I) (M := M) g 0 0 0 :=
  (tensorScaleLaplacian (I := I) (M := M)
    (g := g) (r := 0) (s := 0) 0).comp
      (TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0)
        (by norm_num : (2 : ℝ) = 0 + 2)).toContinuousLinearEquiv.toContinuousLinearMap

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scalarScaleLap_coeff
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 0) :
    (scalarScaleLap (I := I) (M := M) g v).coeff i =
      -TensorEigenIdx.lambda (I := I) (M := M) i * v.coeff i := by
  simp only [scalarScaleLap, ContinuousLinearMap.comp_apply,
    tensorScaleLaplacian_coeff]
  change -TensorEigenIdx.lambda (I := I) (M := M) i *
      (TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0) _ v).coeff i =
    -TensorEigenIdx.lambda (I := I) (M := M) i * v.coeff i
  rw [TensorHs.castEquiv_coeff]

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem rawLap_cc_scalar
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (rawTensorConnLapSmooth (I := I) g 0 0 S).toSection x =
      DifferentialGeometry.Geometry.Operator.ΔG (I := I) g ⟨_, (TensorRSField.scalar0_smooth
          (n := (∞ : WithTop ℕ∞)) S.toSection)⟩ x := by
  let f := TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  let hf := TensorRSField.scalar0_smooth
    (n := (∞ : WithTop ℕ∞)) S.toSection
  have hraw := rawLap_scalar (I := I) (M := M) g hf x
  have hlift :
      (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf).toTensorRSField
          (∞ : WithTop ℕ∞) = S.toSection := by
    simpa only [f, hf] using
      (TensorRSField.lift_scalar0
        (n := (∞ : WithTop ℕ∞)) S.toSection)
  rw [hlift] at hraw
  change (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
      ((rawTensorConnLapSmooth (I := I) g 0 0 S).toSection x
        (Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) (∞ : WithTop ℕ∞) x)) = _
  rw [rawTensorConnLapSmooth_toSection_apply (I := I) (M := M) g 0 0 S x,
    hraw, Tensor0SSpace.toRS0_apply]
  have hone : (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
      (Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (∞ : WithTop ℕ∞) x) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply]
    exact Tensor0SField.one0_apply (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (∞ : WithTop ℕ∞) x Fin.elim0
  rw [hone, one_smul]
  change Tensor0SNabla.tensor0Iso I M x
      ((Tensor0SNabla.tensor0Iso I M x).symm
        (laplacian (I := I) (LeviCivita (I := I) g) g f x)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,
    DifferentialGeometry.Geometry.Operator.laplacian_levi_eq
      (I := I) g hf x]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_scalarLap_le
    (g : SmoothRiemannianMetric I M)
    (v : TensorHs (I := I) (M := M) g 0 0 2) :
    ‖scalarScaleLap (I := I) (M := M) g v‖ ≤ ‖v‖ := by
  change ‖scaleLaplacianFun (I := I) (M := M)
      (TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0) _ v)‖ ≤ ‖v‖
  calc
    _ ≤ ‖TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0) _ v‖ :=
      norm_scaleLaplacianFun_le (I := I) (M := M) _
    _ = ‖v‖ := (TensorHs.castEquiv (I := I) (M := M)
      (g := g) (r := 0) (s := 0) _).norm_map v

end Spectral
end Analysis
end DifferentialGeometry

end
