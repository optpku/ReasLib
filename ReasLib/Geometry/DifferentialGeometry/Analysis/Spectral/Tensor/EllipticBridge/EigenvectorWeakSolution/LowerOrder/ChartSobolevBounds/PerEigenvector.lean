/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartSobolevBounds.VanishingOffKernel
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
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

section LowerOrderWkpNormBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

section Controls

variable (i : TensorEigenIdx (I := I) g r s) (α : M) (K : ℕ)

def eigenvectorPartialLimitWkpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s,
    ∑ k : Fin (Module.finrank ℝ E),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => ((partialLpLimit (I := I) (M := M)
            g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)

def eigenvectorComponentLimitWkpNormSum : ℝ≥0∞ :=
  ∑ p : TensorCompIdx (E := E) r s,
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((componentLpLimit (I := I) (M := M)
          g r s i α p :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)

end Controls

section Families

variable {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s)
  (K : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s)
  (h : ∀ j, eigenvectorResolventChartWkpRegularity g r s (idxOf j) K)

include h

omit [CompleteSpace E] in
theorem partialLpLimit_hasWkpBound {A : J → ℝ≥0∞}
    (hA : ∀ j, eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K ≤ A j)
    (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :
    PouWkpBound (I := I) α K A
      (fun j => (partialLpLimit g r s (idxOf j) α P k : EuclN → ℝ)) := by
  refine HasWkpBound.of_le (chartTargetEuclid_isOpen (I := I) α) (chartCutoffSupport_isCompact (I := I) α)
    (fun j => partialLpLimit_memWkp g r s (idxOf j) α P k K (h j))
    (fun j => partialLpLimit_ae_zero_off g r s (idxOf j) α P k) fun j => ?_
  let N := fun Q l => iteratedWeakSobolevNorm K 2 (partialLpLimit g r s (idxOf j) α Q l)
    (chartTargetEuclid (I := I) α)
  refine le_trans ?_ (hA j)
  exact (Finset.single_le_sum (f := N P) (fun _ _ => zero_le) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun Q => ∑ l, N Q l) (fun _ _ => zero_le) (Finset.mem_univ P))

omit [CompleteSpace E] in
theorem componentLpLimit_hasWkpBound {A : J → ℝ≥0∞}
    (hA : ∀ j, eigenvectorComponentLimitWkpNormSum g r s (idxOf j) α K ≤ A j)
    (P : TensorCompIdx (E := E) r s) :
    PouWkpBound (I := I) α K A
      (fun j => (componentLpLimit g r s (idxOf j) α P : EuclN → ℝ)) := by
  refine HasWkpBound.of_le (chartTargetEuclid_isOpen (I := I) α) (chartCutoffSupport_isCompact (I := I) α)
    (fun j => componentLpLimit_memWkp g r s (idxOf j) α P K (h j))
    (fun j => componentLpLimit_ae_zero_off_chartCutoffSupport g r s (idxOf j) α P) fun j => ?_
  let N := fun Q => iteratedWeakSobolevNorm K 2 (componentLpLimit g r s (idxOf j) α Q)
    (chartTargetEuclid (I := I) α)
  exact (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ P)).trans (hA j)

omit h [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private theorem pou_indicator (A : J → ℝ≥0∞) :
    IsClosedUnderIndicator (chartCutoffSupport (I := I) α) (PouWkpBound (I := I) α K A) :=
  isClosedUnderIndicator_wkp K (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
    (chartCutoffSupport_isCompact (I := I) α).isClosed _ _

omit [CompleteSpace E] in
theorem covPrincipalRotationCoeffLimit_hasWkpBound :
    PouWkpBound (I := I) α K
      (fun j => eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K)
      (fun j => covPrincipalRotationCoeffLimit g r s (idxOf j) α P₀) := by
  have hs := pouWkpBound_closed (I := I) α K
    (fun j => eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K)
  exact covPrincipalRotationCoeffLimit_of_smoothLinearCombination g r s idxOf α P₀ hs
    (pou_indicator (I := I) K α _)
    (partialLpLimit_hasWkpBound g r s idxOf K α h (fun _ => le_rfl))

omit [CompleteSpace E] in
theorem covLowerOrderRotationValueCoeffLimit_hasWkpBound :
    PouWkpBound (I := I) α K
      (fun j => eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K +
        eigenvectorComponentLimitWkpNormSum g r s (idxOf j) α K)
      (fun j => covLowerOrderRotationValueCoeffLimit g r s (idxOf j) α P₀) := by
  have hs := pouWkpBound_closed (I := I) α K
    (fun j => eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K +
      eigenvectorComponentLimitWkpNormSum g r s (idxOf j) α K)
  exact covLowerOrderRotationValueCoeffLimit_of_smoothLinearCombination g r s idxOf α P₀ hs
    (pou_indicator (I := I) K α _)
    (partialLpLimit_hasWkpBound g r s idxOf K α h (fun _ => le_self_add))
    (componentLpLimit_hasWkpBound g r s idxOf K α h (fun _ => le_add_self))

omit [CompleteSpace E] in
theorem weightedGradCoeffDivLimit_hasWkpBound (l : Fin (Module.finrank ℝ E)) :
    PouWkpBound (I := I) α K
      (fun j => eigenvectorComponentLimitWkpNormSum g r s (idxOf j) α K +
        eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K)
      (fun j => weightedGradCoeffDivLimit g r s (idxOf j) α P₀ l) := by
  have hs := pouWkpBound_closed (I := I) α K
    (fun j => eigenvectorComponentLimitWkpNormSum g r s (idxOf j) α K +
      eigenvectorPartialLimitWkpNormSum g r s (idxOf j) α K)
  exact weightedGradCoeffDivLimit_of_smoothLinearCombination g r s idxOf α P₀ hs
    (pou_indicator (I := I) K α _)
    (partialLpLimit_hasWkpBound g r s idxOf K α h (fun _ => le_add_self))
    (componentLpLimit_hasWkpBound g r s idxOf K α h (fun _ => le_self_add)) l

end Families

omit [CompleteSpace E] in
theorem wkpNorm_covPrincipalRotationCoeffLimit_le
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (K : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (covPrincipalRotationCoeffLimit (I := I) (M := M)
            g r s i α P₀ : EuclN → ℝ)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          (∑ P : TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((partialLpLimit (I := I) (M := M)
                    g r s i α P k :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) α)) := by
  obtain ⟨C, hC, hb⟩ := (covPrincipalRotationCoeffLimit_hasWkpBound g r s
    (fun _ : Unit => i) K α P₀ (fun _ => h_pou)).2.2.uniform
  exact ⟨C, hC, hb ()⟩

omit [CompleteSpace E] in
theorem wkpNorm_covLowerOrderRotationValueCoeffLimit_le
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (K : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
            g r s i α P₀ : EuclN → ℝ)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          ((∑ P : TensorCompIdx (E := E) r s,
              ∑ k : Fin (Module.finrank ℝ E),
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                  (fun y => ((partialLpLimit (I := I) (M := M)
                      g r s i α P k :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) α))
            + (∑ p : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                  (fun y => ((componentLpLimit (I := I) (M := M)
                      g r s i α p :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) α))) := by
  obtain ⟨C, hC, hb⟩ := (covLowerOrderRotationValueCoeffLimit_hasWkpBound g r s
    (fun _ : Unit => i) K α P₀ (fun _ => h_pou)).2.2.uniform
  exact ⟨C, hC, hb ()⟩

omit [CompleteSpace E] in
theorem wkpNorm_weightedGradCoeffDivLimit_le
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (K : ℕ) (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E))
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l : EuclN → ℝ)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          ((∑ p : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((componentLpLimit (I := I) (M := M)
                    g r s i α p :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                  EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) α))
            + (∑ p : TensorCompIdx (E := E) r s,
                ∑ l' : Fin (Module.finrank ℝ E),
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    (fun y => ((partialLpLimit (I := I) (M := M)
                        g r s i α p l' :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                      EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) α))) := by
  obtain ⟨C, hC, hb⟩ := (weightedGradCoeffDivLimit_hasWkpBound g r s
    (fun _ : Unit => i) K α P₀ (fun _ => h_pou) l).2.2.uniform
  exact ⟨C, hC, hb ()⟩

end LowerOrderWkpNormBounds

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
