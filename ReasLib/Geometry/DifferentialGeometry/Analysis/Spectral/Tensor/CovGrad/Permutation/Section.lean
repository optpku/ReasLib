/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.PassZero
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Algebra
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Norm

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (sigma : Equiv.Perm (Fin s))
    (R : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i
          (rsDomDomCongrSection (I := I) (M := M) g r s sigma R)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((iteratedCovGrad (I := I) g r s i R).toSection x) :=
  riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g r s sigma R
    (rsDomDomCongrSection (I := I) (M := M) g r s sigma R)
    (fun y d => by
      rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x

omit [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_refl (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : SmoothCcTensor g 0 s) :
    domDomCongrSection g (Equiv.refl (Fin s)) T = T := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [domDomCongrSection_unitModel]
  ext v
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_comp (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ τ : Equiv.Perm (Fin s)) (T : SmoothCcTensor g 0 s) :
    domDomCongrSection g τ (domDomCongrSection g σ T) =
      domDomCongrSection g (σ.trans τ) T := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  ext v
  simp only [ContinuousMultilinearMap.domDomCongr_apply, Equiv.trans_apply]

omit [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_add (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (T U : SmoothCcTensor g 0 s) :
    domDomCongrSection g σ (T + U) = domDomCongrSection g σ T + domDomCongrSection g σ U := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [unitModel_add, domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    domDomCongrSection_unitModel, unitModel_add]
  ext v
  simp only [add_apply, ContinuousMultilinearMap.domDomCongr_apply]

omit [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma domDomCongrSection_smul (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (c : ℝ) (T : SmoothCcTensor g 0 s) :
    domDomCongrSection g σ (c • T) = c • domDomCongrSection g σ T := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [unitModel_smul, domDomCongrSection_unitModel, domDomCongrSection_unitModel, unitModel_smul]
  ext v
  simp only [smul_apply, ContinuousMultilinearMap.domDomCongr_apply]

omit [SigmaCompactSpace M] in
theorem covGrad_domDomCongrSection (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (T : SmoothCcTensor g 0 s) :
    covGrad g 0 s (domDomCongrSection g σ T) =
      domDomCongrSection g (Equiv.Perm.decomposeFin.symm (0, σ)) (covGrad g 0 s T) := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [domDomCongrSection_unitModel]
  exact unitModel_covGrad_domDomCongr g s σ T _ (domDomCongrSection_unitModel g σ T) x

end Spectral
end Analysis
end DifferentialGeometry

end
