/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.Resolvent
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

lemma norm_H1ComplToLp_apply_le (g : SmoothRiemannianMetric I M)
    (v : H1Compl g) :
    ‖H1ComplToLp (I := I) (M := M) g v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on (α := SmoothScalar g) v ?_ ?_
  · have h_cont_lhs : Continuous (fun w : H1Compl g =>
        ‖H1ComplToLp (I := I) (M := M) g w‖) :=
      (H1ComplToLp (I := I) (M := M) g).continuous.norm
    have h_cont_rhs : Continuous (fun w : H1Compl g => ‖w‖) := continuous_norm
    exact isClosed_le h_cont_lhs h_cont_rhs
  · intro a
    have h_eq : H1ComplToLp (I := I) (M := M) g
          ((a : H1Compl g)) =
        smoothToLp (I := I) (M := M) g a := by
      have h := H1ComplToLp_smoothToH1Compl (I := I) (M := M) g a
      simpa using h
    have h_norm : ‖((a : H1Compl g) : H1Compl g)‖ = ‖a‖ := by
      change ‖(UniformSpace.Completion.toCompl a : H1Compl g)‖ = ‖a‖
      exact UniformSpace.Completion.norm_coe a
    rw [h_eq, h_norm]
    exact a.norm_smoothToLp_le

noncomputable def resolventEigenspace (g : SmoothRiemannianMetric I M) (μ : ℝ) :
    Submodule ℝ (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :=
  Module.End.eigenspace
    ((resolventL2 (I := I) (M := M) g).toLinearMap) μ

lemma mem_resolventEigenspace_iff (g : SmoothRiemannianMetric I M) (μ : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    u ∈ resolventEigenspace (I := I) (M := M) g μ ↔
      resolventL2 (I := I) (M := M) g u = μ • u := by
  unfold resolventEigenspace
  rw [Module.End.mem_eigenspace_iff]
  rfl

theorem resolventEigenspace_finiteDim
    (g : SmoothRiemannianMetric I M)
    (hCompact : IsCompactOperator (resolventL2 (I := I) (M := M) g))
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (resolventEigenspace (I := I) (M := M) g μ) := by
  exact ContinuousLinearMap.finite_dimensional_eigenspace hCompact μ hμ

theorem resolventEigenspaces_iSup_orthogonal_eq_bot
    (g : SmoothRiemannianMetric I M)
    (hCompact : IsCompactOperator (resolventL2 (I := I) (M := M) g)) :
    (⨆ μ : ℝ, resolventEigenspace (I := I) (M := M) g μ)ᗮ = ⊥ := by
  have hSymm : (resolventL2 (I := I) (M := M) g).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (resolventL2_isSelfAdjoint (I := I) (M := M) g)
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    hCompact hSymm

def laplacianEigenvalueOf (μ : ℝ) : ℝ := (1 - μ) / μ

theorem resolventL2_firmlyNonexpansive (g : SmoothRiemannianMetric I M) :
    SubtypeFirmness.FirmlyNonexpansive (resolventL2 g) := by
  rw [resolventL2_eq_adjoint_comp]
  apply SubtypeFirmness.firmlyNonexpansive_adjoint_comp_self
  rw [adjoint_resolvent]
  exact norm_H1ComplToLp_apply_le g

theorem resolvent_eigenvalue_mem_unit_interval
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0) :
    0 ≤ μ ∧ μ ≤ 1 := by
  exact (resolventL2_firmlyNonexpansive g).eigenvalue_mem_Icc
    ((mem_resolventEigenspace_iff g μ u).mp hu) hu_ne

theorem resolvent_eigenvalue_nonneg
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0) :
    0 ≤ μ := by
  exact (resolvent_eigenvalue_mem_unit_interval g hu hu_ne).1

theorem resolvent_eigenvalue_le_one
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0) :
    μ ≤ 1 := by
  exact (resolvent_eigenvalue_mem_unit_interval g hu hu_ne).2

theorem laplacianEigenvalueOf_nonneg_of_resolventEigenvalue
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0)
    (hμ_pos : 0 < μ) :
    0 ≤ laplacianEigenvalueOf μ := by
  unfold laplacianEigenvalueOf
  have h_le_one : μ ≤ 1 :=
    resolvent_eigenvalue_le_one (I := I) (M := M) g hu hu_ne
  have h_num_nn : 0 ≤ 1 - μ := by linarith
  exact div_nonneg h_num_nn hμ_pos.le

theorem resolventEigenvector_lifts_to_laplacianDomain
    (g : SmoothRiemannianMetric I M) {μ : ℝ} (hμ : μ ≠ 0)
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) :
    ∃ v : H1Compl g,
      v ∈ laplacianDomain (I := I) (M := M) g ∧
      H1ComplToLp (I := I) (M := M) g v = u := by
  refine ⟨μ⁻¹ • resolvent (I := I) (M := M) g u, ?_, ?_⟩
  · rw [laplacianDomain_mem_iff]
    refine ⟨μ⁻¹ • u, ?_⟩
    rw [(resolvent (I := I) (M := M) g).map_smul]
  · have hRu : resolventL2 (I := I) (M := M) g u = μ • u :=
      (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu
    have h_replace : H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g u) =
        resolventL2 (I := I) (M := M) g u := by
      rw [resolventL2_apply]
    rw [(H1ComplToLp (I := I) (M := M) g).map_smul]
    rw [h_replace, hRu, smul_smul, inv_mul_cancel₀ hμ, one_smul]

theorem laplacianOp_of_resolventEigenvector_lift
    (g : SmoothRiemannianMetric I M) {μ : ℝ} (hμ : μ ≠ 0)
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) :
    laplacianOp (I := I) (M := M) g
        ⟨μ⁻¹ • resolvent (I := I) (M := M) g u,
          (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
            ⟨μ⁻¹ • u, by
              rw [(resolvent (I := I) (M := M) g).map_smul]⟩⟩ =
      -(laplacianEigenvalueOf μ) • u := by
  have hRu : resolventL2 (I := I) (M := M) g u = μ • u :=
    (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu
  have h_eq : (μ⁻¹ • resolvent (I := I) (M := M) g u :
        H1Compl (I := I) (M := M) g) =
      resolvent (I := I) (M := M) g (μ⁻¹ • u) := by
    rw [(resolvent (I := I) (M := M) g).map_smul]
  rw [show (⟨μ⁻¹ • resolvent (I := I) (M := M) g u,
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨μ⁻¹ • u, by
            rw [(resolvent (I := I) (M := M) g).map_smul]⟩⟩ :
        laplacianDomain (I := I) (M := M) g) =
      ⟨resolvent (I := I) (M := M) g (μ⁻¹ • u),
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨μ⁻¹ • u, rfl⟩⟩ from by
    apply Subtype.ext
    exact h_eq]
  rw [laplacianOp_resolvent]
  have h_HRl : H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g (μ⁻¹ • u)) =
      u := by
    rw [(resolvent (I := I) (M := M) g).map_smul]
    rw [(H1ComplToLp (I := I) (M := M) g).map_smul]
    have h_replace : H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g u) =
        resolventL2 (I := I) (M := M) g u := by
      rw [resolventL2_apply]
    rw [h_replace, hRu, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [h_HRl]
  have h_eq_smul : u - (μ⁻¹ • u) = (1 - μ⁻¹) • u := by
    rw [sub_smul, one_smul]
  rw [h_eq_smul]
  unfold laplacianEigenvalueOf
  have h_alg : (1 - μ⁻¹) = -((1 - μ) / μ) := by
    field_simp
    ring
  rw [h_alg, neg_smul]

theorem resolvent_eigenvalues_finite_above
    (g : SmoothRiemannianMetric I M)
    (hCompact : IsCompactOperator (resolventL2 (I := I) (M := M) g))
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite { μ : ℝ |
      Module.End.HasEigenvalue
          ((resolventL2 (I := I) (M := M) g).toLinearMap) μ ∧ ε ≤ |μ| } := by
  exact hCompact.finite_eigenvalues_of_le_norm
    (resolventL2_isPositive g).isSymmetric hε

end Laplacian
end Analysis
end DifferentialGeometry

end
