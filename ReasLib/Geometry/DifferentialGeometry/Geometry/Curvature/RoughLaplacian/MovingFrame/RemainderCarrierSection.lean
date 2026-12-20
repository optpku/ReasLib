/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTraceSmoothness

open DifferentialGeometry.TensorMetric
  (tensor0S_uncurry_cons_eval_orthonormal)
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] in
theorem pointwiseTensorCurv_toSection_eq_genuine_add_bracket_ofOrthonormal
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (w : TangentSpace I x) (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w) m) =
      genuineThirdCurvFieldFib (I := I) (M := M) g s S x e w m +
        bracketThirdCurvFieldFib (I := I) (M := M) g s S x e w m := by
  classical
  have hexp : ∀ u : TangentSpace I x, u = ∑ a : Fin n,
      g.inner x (e a) u • e a := fun u =>
    orthonormalFrame_sum_inner g x e (by simpa using hn) horth u
  rw [tensor0S_uncurry_cons_eval_orthonormal (I := I) (M := M) g
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
      (unitZeroSec (I := I) (M := M) x)) e hexp w m]
  rw [genuineThirdCurvFieldFib, bracketThirdCurvFieldFib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [tensor0S_curry_pointwiseTensorCurv_eq_genuine_add_obstruction
    (I := I) (M := M) g s S x (e a)]
  rw [Tensor0SSpace.toModel_add, add_apply, smul_add]

noncomputable def genuineCurvPureRSubtracted
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    SmoothCcTensor g 0 (s + 1) :=
  pointwiseTensorCurv (I := I) (M := M) g s S - genuineCurvatureOnlySection (I := I) (M := M) g s S

@[simp] lemma genuineCurvPureRSubtracted_toSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    (genuineCurvPureRSubtracted (I := I) (M := M) g s S).toSection =
      (pointwiseTensorCurv (I := I) (M := M) g s S).toSection -
        (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection := by
  rw [genuineCurvPureRSubtracted, SmoothCcTensor.toSection_sub]

theorem genuineCurvPureRSubtracted_toSection_eq_covDeriv_add_bracket
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      n = Module.finrank ℝ (TangentSpace I x) ∧
      (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) ∧
      ∀ (w : TangentSpace I x) (m : Fin s → E),
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
              (genuineCurvPureRSubtracted (I := I) (M := M) g s S).toSection x)
              (unitZeroSec (I := I) (M := M) x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w) m) =
          genuineThirdCurvFieldFibCovDeriv (I := I) (M := M) g s S x e w m +
            bracketThirdCurvFieldFib (I := I) (M := M) g s S x e w m := by
  classical
  obtain ⟨n, e, hn, horth, hGcurv⟩ :=
    GcurvSection_toSection_eq_genuineThirdCurvFieldFibPureR (I := I) (M := M) g s S x
  refine ⟨n, e, hn, horth, fun w m => ?_⟩
  have hsub : Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (genuineCurvPureRSubtracted (I := I) (M := M) g s S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w) m) =
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
            (unitZeroSec (I := I) (M := M) x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w) m) -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection x)
            (unitZeroSec (I := I) (M := M) x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x w) m) := by
    rw [genuineCurvPureRSubtracted_toSection]
    rw [show ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection -
        (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection) x =
      (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x -
        (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection x from rfl]
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x -
            (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection x)
          (unitZeroSec (I := I) (M := M) x) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
          (unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection x)
          (unitZeroSec (I := I) (M := M) x) from
      sub_apply _ _ _]
    rw [Tensor0SSpace.toModel_sub, sub_apply]
  rw [hsub]
  rw [pointwiseTensorCurv_toSection_eq_genuine_add_bracket_ofOrthonormal
    (I := I) (M := M) g s S x e hn horth w m]
  rw [genuineThirdCurvFieldFib_eq_pureR_add_covDeriv (I := I) (M := M) g s S x e w m]
  rw [hGcurv w m]
  ring

noncomputable def movingFrameRemainderSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    SmoothCcTensor g 0 (s + 1) :=
  pointwiseTensorCurv (I := I) (M := M) g s S - genuineCurvatureOnlySection (I := I) (M := M) g s S
    -
    genuineDiffCurvSection (I := I) (M := M) g s S - ricTraceSection (I := I) (M := M) g s S

@[simp] lemma movingFrameRemainderSection_toSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    (movingFrameRemainderSection (I := I) (M := M) g s S).toSection =
      (pointwiseTensorCurv (I := I) (M := M) g s S).toSection -
          (genuineCurvatureOnlySection (I := I) (M := M) g s S).toSection -
          (genuineDiffCurvSection (I := I) (M := M) g s S).toSection -
        (ricTraceSection (I := I) (M := M) g s S).toSection := by
  rw [movingFrameRemainderSection, SmoothCcTensor.toSection_sub,
    SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub]

theorem movingFrameRemainderSection_eq_pureRSubtracted_sub_genuineDiff_ricTrace
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    movingFrameRemainderSection (I := I) (M := M) g s S =
      genuineCurvPureRSubtracted (I := I) (M := M) g s S -
        (genuineDiffCurvSection (I := I) (M := M) g s S +
          ricTraceSection (I := I) (M := M) g s S) := by
  rw [movingFrameRemainderSection, genuineCurvPureRSubtracted]
  abel

end Curvature
end Geometry
end DifferentialGeometry
