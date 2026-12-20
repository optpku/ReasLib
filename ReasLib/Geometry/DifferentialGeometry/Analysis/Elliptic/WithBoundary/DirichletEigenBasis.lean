/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSpectrum
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletVariationalLaplacian
import ReasLib.Analysis.InnerProductSpace.CompactSpectrum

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

theorem resolvent_eigenvalues_countable
    (g : SmoothRiemannianMetric (I_half n) M) :
    Set.Countable { μ : ℝ |
      Module.End.HasEigenvalue (resolventDirichletL2 g).toLinearMap μ } := by
  exact (resolventDirichletL2_isCompactOperator g).countable_eigenvalues_of_injective
    (resolventDirichletL2_isPositive g).isSymmetric (resolventDirichletL2_injective g)

instance instCountableResolventEigenvalues
    (g : SmoothRiemannianMetric (I_half n) M) :
    Countable (Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :=
  (resolvent_eigenvalues_countable g).to_subtype

noncomputable instance instEncodableResolventEigenvalues
    (g : SmoothRiemannianMetric (I_half n) M) :
    Encodable (Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :=
  Encodable.ofCountable _

noncomputable instance instFiniteDimensionalResolventEigenspace
    {g : SmoothRiemannianMetric (I_half n) M}
    (μ : Module.End.Eigenvalues (resolventDirichletL2 g).toLinearMap) :
    FiniteDimensional ℝ (resolventEigenspace g μ.1) :=
  (resolventDirichletL2_isCompactOperator g).finiteDimensional_eigenspace_of_injective
    (resolventDirichletL2_injective g) μ

abbrev DirichletLaplacianEigenIndex
    (g : SmoothRiemannianMetric (I_half n) M) :=
  (resolventDirichletL2 g).EigenIndex

noncomputable def dirichletLaplacianHilbertBasis
    (g : SmoothRiemannianMetric (I_half n) M) :
    HilbertBasis (DirichletLaplacianEigenIndex g) ℝ
      (Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) :=
  (resolventDirichletL2_isCompactOperator g).hilbertEigenbasis
    (resolventDirichletL2_isPositive g).isSymmetric (resolventDirichletL2_injective g)

theorem resolventDirichletL2_apply_dirichletLaplacianHilbertBasis
    (g : SmoothRiemannianMetric (I_half n) M)
    (i : DirichletLaplacianEigenIndex g) :
    resolventDirichletL2 g (dirichletLaplacianHilbertBasis g i) =
      i.1.1 • dirichletLaplacianHilbertBasis g i := by
  exact (resolventDirichletL2_isCompactOperator g).apply_hilbertEigenbasis
    (resolventDirichletL2_isPositive g).isSymmetric (resolventDirichletL2_injective g) i

def dirichletLaplacianEigenvalue
    {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) : ℝ :=
  (1 - i.1.1) / i.1.1

theorem dirichletLaplacianEigenvalue_nonneg
    {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) :
    0 ≤ dirichletLaplacianEigenvalue i := by
  obtain ⟨u, hu, hune⟩ := Module.End.HasEigenvalue.exists_hasEigenvector i.1.property
  unfold dirichletLaplacianEigenvalue
  exact div_nonneg
    (sub_nonneg.mpr (resolvent_eigenvalue_le_one g hu hune))
    (resolvent_eigenvalue_pos g i.1.property).le

theorem one_add_dirichletLaplacianEigenvalue_eq_inv
    {g : SmoothRiemannianMetric (I_half n) M}
    (i : DirichletLaplacianEigenIndex g) :
    1 + dirichletLaplacianEigenvalue i = i.1.1⁻¹ := by
  unfold dirichletLaplacianEigenvalue
  field_simp [ne_of_gt (resolvent_eigenvalue_pos g i.1.property)]
  ring

private lemma dirichletLaplacianEigenvector_mem
    (g : SmoothRiemannianMetric (I_half n) M)
    (i : DirichletLaplacianEigenIndex g) :
    i.1.1⁻¹ • resolventDirichlet g (dirichletLaplacianHilbertBasis g i) ∈
      dirichletLaplacianDomain g := by
  rw [dirichletLaplacianDomain_mem_iff]
  refine ⟨i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i, ?_⟩
  rw [(resolventDirichlet g).map_smul]

noncomputable def dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (I_half n) M)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacianDomain g :=
  ⟨i.1.1⁻¹ • resolventDirichlet g (dirichletLaplacianHilbertBasis g i),
    dirichletLaplacianEigenvector_mem g i⟩

theorem H1ComplDirichletToLp_dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (I_half n) M)
    (i : DirichletLaplacianEigenIndex g) :
    H1ComplDirichletToLp g
        (dirichletLaplacianEigenvector g i : H1ComplDirichlet g) =
      dirichletLaplacianHilbertBasis g i := by
  change H1ComplDirichletToLp g
      (i.1.1⁻¹ • resolventDirichlet g (dirichletLaplacianHilbertBasis g i)) =
    dirichletLaplacianHilbertBasis g i
  rw [(H1ComplDirichletToLp g).map_smul]
  rw [show H1ComplDirichletToLp g
      (resolventDirichlet g (dirichletLaplacianHilbertBasis g i)) =
      resolventDirichletL2 g (dirichletLaplacianHilbertBasis g i) from
        (resolventDirichletL2_apply g _).symm]
  rw [resolventDirichletL2_apply_dirichletLaplacianHilbertBasis,
    smul_smul, inv_mul_cancel₀ (ne_of_gt (resolvent_eigenvalue_pos g i.1.property)), one_smul]

theorem dirichletLaplacian_dirichletLaplacianEigenvector
    (g : SmoothRiemannianMetric (I_half n) M)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacian g (dirichletLaplacianEigenvector g i) =
      -(dirichletLaplacianEigenvalue i) •
        dirichletLaplacianHilbertBasis g i := by
  rw [dirichletLaplacian_apply,
    H1ComplDirichletToLp_dirichletLaplacianEigenvector]
  have hpreimage : (dirichletResolventEquiv g).symm
      (dirichletLaplacianEigenvector g i) =
      i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i := by
    apply resolventDirichlet_injective g
    rw [resolventDirichlet_dirichletResolventEquiv_symm]
    change i.1.1⁻¹ • resolventDirichlet g
        (dirichletLaplacianHilbertBasis g i) =
      resolventDirichlet g
        (i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i)
    rw [(resolventDirichlet g).map_smul]
  rw [hpreimage]
  unfold dirichletLaplacianEigenvalue
  have halg : (1 : ℝ) - i.1.1⁻¹ = -((1 - i.1.1) / i.1.1) := by
    field_simp [(ne_of_gt (resolvent_eigenvalue_pos g i.1.property))]
    ring
  calc
    dirichletLaplacianHilbertBasis g i -
        i.1.1⁻¹ • dirichletLaplacianHilbertBasis g i =
      ((1 : ℝ) - i.1.1⁻¹) • dirichletLaplacianHilbertBasis g i := by
        rw [sub_smul, one_smul]
    _ = -((1 - i.1.1) / i.1.1) •
        dirichletLaplacianHilbertBasis g i := by rw [halg]

theorem integral_dirichletLaplacianHilbertBasis_mul_laplacian
    (g : SmoothRiemannianMetric (I_half n) M)
    (i : DirichletLaplacianEigenIndex g) (φ : SmoothScalarDirichlet g) :
    (∫ x, dirichletLaplacianHilbertBasis g i x *
        DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := I_half n) g φ.smooth φ.interior_support x
      ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) =
      -dirichletLaplacianEigenvalue i *
        ∫ x, dirichletLaplacianHilbertBasis g i x * φ.toFun x
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  have h := integral_dirichletLaplacian_mul_smooth g
    (dirichletLaplacianEigenvector g i) φ
  rw [H1ComplDirichletToLp_dirichletLaplacianEigenvector,
    dirichletLaplacian_dirichletLaplacianEigenvector] at h
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (-dirichletLaplacianEigenvalue i)
    (dirichletLaplacianHilbertBasis g i)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
