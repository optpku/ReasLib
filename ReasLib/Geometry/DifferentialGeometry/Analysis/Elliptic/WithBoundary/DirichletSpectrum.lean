/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletCompactness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletDensity
import ReasLib.Analysis.InnerProductSpace.CompactSpectrum
import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary
namespace Dirichlet

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem resolventDirichletL2_eq_adjoint_comp (g : SmoothRiemannianMetric (I_half n) M) :
    resolventDirichletL2 g = (resolventDirichlet g).adjoint.comp (resolventDirichlet g) := by
  rw [adjoint_resolventDirichlet]
  rfl

theorem resolventDirichletL2_isPositive (g : SmoothRiemannianMetric (I_half n) M) :
    (resolventDirichletL2 g).IsPositive := by
  rw [resolventDirichletL2_eq_adjoint_comp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem resolventDirichletL2_symm
    (g : SmoothRiemannianMetric (I_half n) M)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) :
    ⟪resolventDirichletL2 g f, h⟫_ℝ =
      ⟪f, resolventDirichletL2 g h⟫_ℝ := by
  exact (resolventDirichletL2_isPositive g).isSymmetric f h

theorem resolventDirichletL2_isSelfAdjoint
    (g : SmoothRiemannianMetric (I_half n) M) :
    IsSelfAdjoint (resolventDirichletL2 g) := by
  exact (resolventDirichletL2_isPositive g).isSelfAdjoint

theorem resolventDirichletL2_injective
    (g : SmoothRiemannianMetric (I_half n) M) :
    Function.Injective (resolventDirichletL2 g) := by
  rw [resolventDirichletL2_eq_adjoint_comp, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.adjoint_comp_self_injective_iff]
  exact resolventDirichlet_injective g

noncomputable def resolventEigenspace
    (g : SmoothRiemannianMetric (I_half n) M) (μ : ℝ) :
    Submodule ℝ
      (Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) :=
  Module.End.eigenspace (resolventDirichletL2 g).toLinearMap μ

lemma mem_resolventEigenspace_iff
    (g : SmoothRiemannianMetric (I_half n) M) (μ : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) :
    u ∈ resolventEigenspace g μ ↔ resolventDirichletL2 g u = μ • u := by
  unfold resolventEigenspace
  rw [Module.End.mem_eigenspace_iff]
  rfl

theorem resolventEigenspace_zero_eq_bot
    (g : SmoothRiemannianMetric (I_half n) M) :
    resolventEigenspace g 0 = ⊥ := by
  unfold resolventEigenspace
  rw [Module.End.eigenspace_zero]
  rw [LinearMap.ker_eq_bot]
  exact resolventDirichletL2_injective g

theorem resolventEigenspace_finiteDim
    (g : SmoothRiemannianMetric (I_half n) M)
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (resolventEigenspace g μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace
    (resolventDirichletL2_isCompactOperator g) μ hμ

theorem resolventEigenspaces_iSup_orthogonal_eq_bot
    (g : SmoothRiemannianMetric (I_half n) M) :
    (⨆ μ : ℝ, resolventEigenspace g μ)ᗮ = ⊥ := by
  have hSymm : (resolventDirichletL2 g).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (resolventDirichletL2_isSelfAdjoint g)
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (resolventDirichletL2_isCompactOperator g) hSymm

theorem resolventDirichletL2_firmlyNonexpansive (g : SmoothRiemannianMetric (I_half n) M) :
    SubtypeFirmness.FirmlyNonexpansive (resolventDirichletL2 g) := by
  rw [resolventDirichletL2_eq_adjoint_comp]
  apply SubtypeFirmness.firmlyNonexpansive_adjoint_comp_self
  rw [adjoint_resolventDirichlet]
  exact norm_H1ComplDirichletToLp_apply_le g

theorem resolvent_eigenvalue_mem_unit_interval
    (g : SmoothRiemannianMetric (I_half n) M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)}
    (hu : u ∈ resolventEigenspace g μ) (hu_ne : u ≠ 0) :
    0 ≤ μ ∧ μ ≤ 1 := by
  exact (resolventDirichletL2_firmlyNonexpansive g).eigenvalue_mem_Icc
    ((mem_resolventEigenspace_iff g μ u).mp hu) hu_ne

theorem resolvent_eigenvalue_nonneg
    (g : SmoothRiemannianMetric (I_half n) M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)}
    (hu : u ∈ resolventEigenspace g μ) (hu_ne : u ≠ 0) :
    0 ≤ μ := by
  exact (resolvent_eigenvalue_mem_unit_interval g hu hu_ne).1

theorem resolvent_eigenvalue_le_one
    (g : SmoothRiemannianMetric (I_half n) M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)}
    (hu : u ∈ resolventEigenspace g μ) (hu_ne : u ≠ 0) :
    μ ≤ 1 := by
  exact (resolvent_eigenvalue_mem_unit_interval g hu hu_ne).2

theorem resolvent_eigenvalue_pos
    (g : SmoothRiemannianMetric (I_half n) M) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (resolventDirichletL2 g).toLinearMap μ) :
    0 < μ := by
  obtain ⟨u, hu, hune⟩ := hμ.exists_hasEigenvector
  have hnonneg : 0 ≤ μ := resolvent_eigenvalue_nonneg g hu hune
  have hne : μ ≠ 0 := by
    intro hzero
    change u ∈ resolventEigenspace g μ at hu
    rw [hzero, resolventEigenspace_zero_eq_bot, Submodule.mem_bot] at hu
    exact hune hu
  exact lt_of_le_of_ne hnonneg hne.symm

theorem resolvent_eigenvalues_finite_above
    (g : SmoothRiemannianMetric (I_half n) M)
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {μ : ℝ |
      Module.End.HasEigenvalue (resolventDirichletL2 g).toLinearMap μ ∧
        ε ≤ |μ|} := by
  exact (resolventDirichletL2_isCompactOperator g).finite_eigenvalues_of_le_norm
    (resolventDirichletL2_isPositive g).isSymmetric hε

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
