/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Variational.Defs
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Positive


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def tensorResolventL2 (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorL2 r s g →L[ℝ] TensorL2 r s g :=
  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
    (tensorResolvent (I := I) (M := M) g r s)


omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorResolventL2_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f : TensorL2 r s g) :
    tensorResolventL2 (I := I) (M := M) g r s f =
      TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (tensorResolvent (I := I) (M := M) g r s f) := rfl


omit [NeZero (Module.finrank ℝ E)] in
theorem adjoint_tensorResolvent (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    (tensorResolvent g r s).adjoint = TensorH1ComplToTensorL2 g r s := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun v f => ?_
  rw [← tensorResolvent_inner_eq_lpFunctional, real_inner_comm]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_eq_adjoint_comp (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    tensorResolventL2 g r s = (tensorResolvent g r s).adjoint.comp (tensorResolvent g r s) := by
  rw [adjoint_tensorResolvent]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_isPositive (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    (tensorResolventL2 g r s).IsPositive := by
  rw [tensorResolventL2_eq_adjoint_comp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f h : TensorL2 r s g) :
    ⟪tensorResolventL2 (I := I) (M := M) g r s f, h⟫_ℝ =
      ⟪f, tensorResolventL2 (I := I) (M := M) g r s h⟫_ℝ := by
  exact (tensorResolventL2_isPositive g r s).isSymmetric f h

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsSelfAdjoint (tensorResolventL2 (I := I) (M := M) g r s) := by
  exact (tensorResolventL2_isPositive g r s).isSelfAdjoint

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
