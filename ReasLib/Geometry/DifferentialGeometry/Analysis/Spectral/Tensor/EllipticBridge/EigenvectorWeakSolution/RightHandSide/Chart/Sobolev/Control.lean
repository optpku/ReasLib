/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartSobolevBounds.Uniform
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergenceSobolevBound

open DifferentialGeometry.Analysis.Spectral
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section MainResults

section Aggregate

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)
  (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)

def eigenvectorChartComponentWkpNorm : ℝ≥0∞ :=
  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
    (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) α P₀ :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
    (chartTargetEuclid (I := I) (M := M) α)

def eigenvectorChartRHSWkpControl : ℝ≥0∞ :=
  eigenvectorChartComponentWkpNorm (I := I) (M := M) g r s i α P₀ K +
    eigenvectorCrossLeftWkpControl (I := I) (M := M) g r s i α K +
    eigenvectorCrossRightWkpControl (I := I) (M := M) g r s i α K +
    eigenvectorPartialLimitWkpNormSum (I := I) (M := M) g r s i α K +
    eigenvectorComponentLimitWkpNormSum (I := I) (M := M) g r s i α K +
    eigenvectorCrossRightLimitWkpNormSum (I := I) (M := M) g r s i α K +
    eigenvectorCutoffPartialLimitWkpNormSum (I := I) (M := M) g r s i α K

end Aggregate

private lemma le_sevenSum (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ≥0∞) :
    a₁ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∧
      a₂ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∧
      a₃ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∧
      a₄ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∧
      a₅ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∧
      a₆ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ ∧
      a₇ ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat' first | exact le_add_self | exact le_self_add | refine le_trans ?_ le_self_add

section Domination

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)
  (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)

omit [CompleteSpace E] in
lemma eigenvectorChartComponentWkpNorm_le_rhsWkpControl :
    eigenvectorChartComponentWkpNorm (I := I) (M := M) g r s i α P₀ K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]; exact (le_sevenSum _ _ _ _ _ _ _).1

omit [CompleteSpace E] in
lemma eigenvectorCrossLeftWkpControl_le_rhsWkpControl :
    eigenvectorCrossLeftWkpControl (I := I) (M := M) g r s i α K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]; exact (le_sevenSum _ _ _ _ _ _ _).2.1

omit [CompleteSpace E] in
lemma eigenvectorCrossRightWkpControl_le_rhsWkpControl :
    eigenvectorCrossRightWkpControl (I := I) (M := M) g r s i α K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]; exact (le_sevenSum _ _ _ _ _ _ _).2.2.1

omit [CompleteSpace E] in
lemma eigenvectorPartialLimitWkpNormSum_le_rhsWkpControl :
    eigenvectorPartialLimitWkpNormSum (I := I) (M := M) g r s i α K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]; exact (le_sevenSum _ _ _ _ _ _ _).2.2.2.1

omit [CompleteSpace E] in
lemma eigenvectorComponentLimitWkpNormSum_le_rhsWkpControl :
    eigenvectorComponentLimitWkpNormSum (I := I) (M := M) g r s i α K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]
  exact (le_sevenSum _ _ _ _ _ _ _).2.2.2.2.1

omit [CompleteSpace E] in
lemma eigenvectorCrossRightLimitWkpNormSum_le_rhsWkpControl :
    eigenvectorCrossRightLimitWkpNormSum (I := I) (M := M) g r s i α K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]
  exact (le_sevenSum _ _ _ _ _ _ _).2.2.2.2.2.1

omit [CompleteSpace E] in
lemma eigenvectorCutoffPartialLimitWkpNormSum_le_rhsWkpControl :
    eigenvectorCutoffPartialLimitWkpNormSum (I := I) (M := M) g r s i α K
      ≤ eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  rw [eigenvectorChartRHSWkpControl]
  exact (le_sevenSum _ _ _ _ _ _ _).2.2.2.2.2.2

omit [CompleteSpace E] in
lemma eigenvectorPartialComponent_le_rhsWkpControl :
    eigenvectorPartialLimitWkpNormSum g r s i α K + eigenvectorComponentLimitWkpNormSum g r s i α K
      ≤ eigenvectorChartRHSWkpControl g r s i α P₀ K := by
  unfold eigenvectorChartRHSWkpControl
  refine le_trans (le_trans ?_ le_self_add) le_self_add
  rw [add_assoc]
  exact le_add_self

omit [CompleteSpace E] in
lemma eigenvectorRightCutoff_le_rhsWkpControl :
    eigenvectorCrossRightLimitWkpNormSum g r s i α K +
      eigenvectorCutoffPartialLimitWkpNormSum g r s i α K ≤
        eigenvectorChartRHSWkpControl g r s i α P₀ K := by
  unfold eigenvectorChartRHSWkpControl
  rw [add_assoc]
  exact le_add_self

omit [CompleteSpace E] in
lemma crossRightGradCoeffDivLimit_memWkp
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (crossRightGradCoeffDivLimit_hasWkpBound g r s (fun _ : Unit => i) α P₀ K
    (fun _ => h_pou)).1 ()

end Domination

section Families

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s)
  (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)

omit [CompleteSpace E] in
theorem eigenvectorChartRHSNumerator_hasWkpBound
    (h : ∀ j, eigenvectorResolventChartWkpRegularity g r s (idxOf j) K) :
    CutoffWkpBound (I := I) α K
      (fun j => eigenvectorChartRHSWkpControl g r s (idxOf j) α P₀ K)
      (fun j => eigenvectorChartRHSNumerator g r s (idxOf j) α P₀) := by
  let A := fun j => eigenvectorChartRHSWkpControl g r s (idxOf j) α P₀ K
  have hs := cutoffWkpBound_closed (I := I) α K A
  have hK := chartCutoffSupport_subset_cutoffChartKernelEuclid (I := I) α
  refine eigenvectorChartRHSNumerator_of_smoothLinearCombination g r s idxOf α P₀ hs
    ?_ (fun P => ?_) (fun P => ?_) ?_ ?_ (fun l => ?_) ?_
  · refine HasWkpBound.of_le (chartTargetEuclid_isOpen (I := I) α)
      (cutoffChartKernelEuclid_isCompact (I := I) α)
      (fun j => eigenvectorChartComponentFun_memWkp g r s (idxOf j) α P₀ K (h j)) ?_
      (fun j => eigenvectorChartComponentWkpNorm_le_rhsWkpControl g r s (idxOf j) α P₀ K)
    intro j
    apply Filter.Eventually.mono (tensorL2ChartComponent_ae_zero_off_chartCutoffSupport
      (I := I) g r s (tensorResolventEigenbasisVec
        (tensorResolventL2_isCompactOperator g r s) (idxOf j)) α P₀)
    exact fun _ hx hy => hx (fun hk => hy (hK hk))
  · exact (crossLeftLimitComponent_hasWkpBound g r s idxOf K h α P).mono Set.Subset.rfl
      fun j => eigenvectorCrossLeftWkpControl_le_rhsWkpControl g r s (idxOf j) α P₀ K
  · exact (crossRightLimitComponent_hasWkpBound g r s idxOf K
      (fun j β Q => (h j β Q).le_of_le (Nat.le_succ K)) α P).mono Set.Subset.rfl
      fun j => eigenvectorCrossRightWkpControl_le_rhsWkpControl g r s (idxOf j) α P₀ K
  · exact (covPrincipalRotationCoeffLimit_hasWkpBound g r s idxOf K α P₀ h).mono hK
      fun j => eigenvectorPartialLimitWkpNormSum_le_rhsWkpControl g r s (idxOf j) α P₀ K
  · exact (covLowerOrderRotationValueCoeffLimit_hasWkpBound g r s idxOf K α P₀ h).mono hK
      fun j => eigenvectorPartialComponent_le_rhsWkpControl g r s (idxOf j) α P₀ K
  · refine (weightedGradCoeffDivLimit_hasWkpBound g r s idxOf K α P₀ h l).mono hK fun j => ?_
    rw [add_comm]
    exact eigenvectorPartialComponent_le_rhsWkpControl g r s (idxOf j) α P₀ K
  · exact (crossRightGradCoeffDivLimit_hasWkpBound g r s idxOf α P₀ K h).mono Set.Subset.rfl
      fun j => eigenvectorRightCutoff_le_rhsWkpControl g r s (idxOf j) α P₀ K

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_hasWkpBound
    (h : ∀ j, eigenvectorResolventChartWkpRegularity g r s (idxOf j) K) :
    CutoffWkpBound (I := I) α K
      (fun j => ENNReal.ofReal (idxOf j).fst.val⁻¹ *
        eigenvectorChartRHSWkpControl g r s (idxOf j) α P₀ K)
      (fun j => eigenvectorChartRHS g r s (idxOf j) α P₀) := by
  refine (eigenvectorChartRHSNumerator_hasWkpBound g r s idxOf α P₀ K h).const_mul_of_ae_eq
    (by norm_num) (chartTargetEuclid_isOpen (I := I) α) (fun j => (idxOf j).fst.val⁻¹)
    (fun _ => EventuallyEq.rfl) fun j => ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (idxOf j).fst.val_pos.le)]

end Families

end MainResults

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
