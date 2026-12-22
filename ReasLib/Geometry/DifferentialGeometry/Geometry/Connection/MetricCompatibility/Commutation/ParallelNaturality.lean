/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.RankZero
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.SecondDerivativeBound

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma covGrad_apply_unit_eval
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (y : M)
    (v : Fin 3 → TangentSpace I y) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
          (covGrad (I := I) (M := M) g 0 2 T₀).toSection y)
          (unitZeroSec (I := I) (M := M) y)) v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
          tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ y (v 0))
          (unitZeroSec (I := I) (M := M) y))
        (Matrix.vecTail v) := by
  exact covGrad_toSection_apply_eval (I := I) (M := M) g 0 2 T₀ y
    (unitZeroSec (I := I) (M := M) y) v

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem tensorRSCovariantDerivative_zeroS_unit_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯)
    (x : M) (v : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g)
          (fun y : M => σ y) x v)
        (unitZeroSec (I := I) (M := M) x) =
      Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g)
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from σ y)
            (unitZeroSec (I := I) (M := M) y))
        x v := by
  classical
  rw [tensorRSCovariantDerivative_apply (I := I) (M := M) 0 s
    (LeviCivita (I := I) g) σ (unitZeroSec (I := I) (M := M)) x v]
  rw [show (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g)
        (fun y : M => unitZeroSec (I := I) (M := M) y) x v) = 0 from
    tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (LeviCivita (I := I) g) x v]
  rw [map_zero, sub_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
open DifferentialGeometry.Geometry.Curvature in
protected theorem Internal.covGrad_scalar0_apply (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) (x : M) (X : TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          (covGrad (I := I) (M := M) g 0 0 S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 => X) =
      mvfderiv (I := I) (TensorRSField.scalar0 S.toSection) x X := by
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g 0 0 S x
    (unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [tensorCovDerivAt_def,
    tensorRSCovariantDerivative_zeroS_unit_eval,
    Tensor0SNabla.tensor0SCovariantDerivative_apply_zero]
  change Tensor0SNabla.tensor0Iso I M x
      ((Tensor0SNabla.tensor0Iso I M x).symm
        (mvfderiv (I := I)
          (Tensor0SNabla.scalarFn I M (fun y => S.toSection y
            (unitZeroSec (I := I) (M := M) y))) x X)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  funext y
  rw [Tensor0SNabla.scalarFn_eq_apply_zero]
  simp only [TensorRSField.scalar0, Tensor0SField.toScalarField,
    TensorRSField.rs0_apply]
  change Tensor0SSpace.toModel (S.toSection y (unitZeroSec (I := I) y)) 0 =
    Tensor0SSpace.toModel (S.toSection y
      (Tensor0SField.one0 (I := I) (M := M) ∞ y)) Fin.elim0
  congr 2
  exact Subsingleton.elim _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma covGrad_covDeriv_at_unit_eq
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (v : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        tensorRSCovariantDerivative I M 0 3 (LeviCivita (I := I) g)
          (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x v)
        (unitZeroSec (I := I) (M := M) x) =
      Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g)
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
            (covGrad (I := I) (M := M) g 0 2 T₀).toSection y)
            (unitZeroSec (I := I) (M := M) y))
        x v :=
  tensorRSCovariantDerivative_zeroS_unit_eval g 3 (covGrad g 0 2 T₀).toSection x v

end Connection
end Geometry
end DifferentialGeometry

end
