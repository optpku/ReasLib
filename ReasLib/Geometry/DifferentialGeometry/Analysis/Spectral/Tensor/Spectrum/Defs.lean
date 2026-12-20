/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.Adjoint
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Resolvent
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.CompactInclusion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import ReasLib.Analysis.InnerProductSpace.CompactSpectrum
import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorResolventEigenspace
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (μ : ℝ) :
    Submodule ℝ (TensorL2 r s g) :=
  Module.End.eigenspace
    ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ

omit [NeZero (Module.finrank ℝ E)] in
lemma mem_tensorResolventEigenspace_iff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (μ : ℝ)
    (u : TensorL2 r s g) :
    u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ ↔
      tensorResolventL2 (I := I) (M := M) g r s u = μ • u := by
  unfold tensorResolventEigenspace
  rw [Module.End.mem_eigenspace_iff]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspace_finiteDim
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (tensorResolventEigenspace
      (I := I) (M := M) g r s μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace h_compact μ hμ

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspaces_iSup_orthogonal_eq_bot
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    (⨆ μ : ℝ, tensorResolventEigenspace
      (I := I) (M := M) g r s μ)ᗮ = ⊥ := by
  have hSymm : (tensorResolventL2 (I := I) (M := M) g r s).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (tensorResolventL2_isSelfAdjoint (I := I) (M := M) g r s)
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    h_compact hSymm

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolvent_eigenvalues_finite_above
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite { μ : ℝ |
      Module.End.HasEigenvalue
          ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ ∧
        ε ≤ |μ| } := by
  exact h_compact.finite_eigenvalues_of_le_norm
    (tensorResolventL2_isPositive g r s).isSymmetric hε

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_TensorH1ComplToTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) := by
  have h_dense_toL2 :
      DenseRange (DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2
        (g := g) (r := r) (s := s)) :=
    DifferentialGeometry.Integral.L2.SmoothCcTensor.denseRange_toL2
      (g := g) (r := r) (s := s)
  have h_subset :
      Set.range (DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2
        (g := g) (r := r) (s := s)) ⊆
        Set.range (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) := by
    rintro y ⟨S, hS⟩
    have h_toL2 : DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2
        (g := g) (r := r) (s := s) S = (S : TensorL2 r s g) := by
      exact DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2_apply
        (g := g) (r := r) (s := s) S
    refine ⟨smoothToTensorH1Compl (I := I) (M := M) g r s ⟨S⟩, ?_⟩
    have h_coe := TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
      (I := I) (M := M) g r s ⟨S⟩
    rw [h_coe]
    change (S : TensorL2 r s g) = y
    rw [← h_toL2, hS]
  exact h_dense_toL2.mono h_subset

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolvent_injective
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Function.Injective (tensorResolvent (I := I) (M := M) g r s) := by
  rw [← ContinuousLinearMap.denseRange_adjoint_iff, adjoint_tensorResolvent]
  exact denseRange_TensorH1ComplToTensorL2 g r s

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_injective
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Function.Injective (tensorResolventL2 (I := I) (M := M) g r s) := by
  rw [tensorResolventL2_eq_adjoint_comp, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.adjoint_comp_self_injective_iff]
  exact tensorResolvent_injective g r s

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspace_zero_eq_bot
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    tensorResolventEigenspace (I := I) (M := M) g r s 0 = ⊥ := by
  unfold tensorResolventEigenspace
  rw [Module.End.eigenspace_zero]
  rw [LinearMap.ker_eq_bot]
  exact tensorResolventL2_injective (I := I) (M := M) g r s

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_firmlyNonexpansive (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SubtypeFirmness.FirmlyNonexpansive (tensorResolventL2 g r s) := by
  rw [tensorResolventL2_eq_adjoint_comp]
  apply SubtypeFirmness.firmlyNonexpansive_adjoint_comp_self
  rw [adjoint_tensorResolvent]
  exact norm_TensorH1ComplToTensorL2_apply_le g r s

omit [NeZero (Module.finrank ℝ E)] in
theorem mul_norm_sq_eq_h1Norm_tensorResolvent_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ) :
    μ * (‖u‖ ^ 2) =
      ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 := by
  have h := (tensorResolvent g r s).apply_norm_sq_eq_inner_adjoint_left u
  rw [← tensorResolventL2_eq_adjoint_comp,
    (mem_tensorResolventEigenspace_iff g r s μ u).mp hu,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  exact h.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolvent_eigenvalue_mem_unit_interval
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {μ : ℝ} {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ)
    (hu_ne : u ≠ 0) :
    μ ∈ Set.Ioc (0 : ℝ) 1 := by
  have h := (tensorResolventL2_firmlyNonexpansive g r s).eigenvalue_mem_Icc
    ((mem_tensorResolventEigenspace_iff g r s μ u).mp hu) hu_ne
  refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
  rintro rfl
  rw [tensorResolventEigenspace_zero_eq_bot, Submodule.mem_bot] at hu
  exact hu_ne hu

def tensorLaplacianEigenvalueOf (μ : ℝ) : ℝ := (1 - μ) / μ

theorem tensorLaplacianEigenvalueOf_nonneg_of_resolventEigenvalue
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ tensorLaplacianEigenvalueOf μ := by
  unfold tensorLaplacianEigenvalueOf
  obtain ⟨hμ_pos, hμ_le_one⟩ := hμ
  have h_num_nn : 0 ≤ 1 - μ := by linarith
  exact div_nonneg h_num_nn hμ_pos.le

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
