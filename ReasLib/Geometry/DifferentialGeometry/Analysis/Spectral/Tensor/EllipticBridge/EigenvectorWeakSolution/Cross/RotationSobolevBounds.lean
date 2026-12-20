/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartitionOfUnitySobolev.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightLimit

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section Controls

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)
  (α : M) (K : ℕ)

def eigenvectorCrossLeftWkpControl : ℝ≥0∞ :=
  ∑ β ∈ transportChartCenters (I := I) α, covGradAggregate g r s i K β


def eigenvectorCrossRightWkpControl : ℝ≥0∞ :=
  ∑ β ∈ transportChartCenters (I := I) (M := M) α,
    ∑ Q : TensorCompIdx (E := E) r s,
      resolventH1ComplChartWkpNorm (I := I) (M := M) g r s i K β Q

end Controls

section Families

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s) (K : ℕ)

omit [CompleteSpace E] in
theorem crossRightLimitComponent_hasWkpBound
    (h : ∀ j β Q, MemWkp K 2 (tensorL2ChartComponent (I := I) g r s
      (TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s (idxOf j))) β Q)
      (chartTargetEuclid (I := I) β))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    CutoffWkpBound (I := I) α K (fun j => eigenvectorCrossRightWkpControl g r s (idxOf j) α K)
      (fun j => (crossRightLimitComponent g r s (idxOf j) α P : EuclN → ℝ)) := by
  refine tensorL2ChartComponentCutoff_hasWkpBound (I := I) g r s
    (fun j => TensorH1ComplToTensorL2 g r s (eigenvectorResolvent g r s (idxOf j)))
    α P K _ h fun β hβ Q => ENNReal.HasPolynomialBound.of_le fun j => ?_
  let N := resolventH1ComplChartWkpNorm g r s (idxOf j) K
  exact (Finset.single_le_sum (f := N β) (fun _ _ => zero_le) (Finset.mem_univ Q)).trans
    (Finset.single_le_sum (f := fun γ => ∑ R, N γ R) (fun _ _ => zero_le) hβ)

omit [CompleteSpace E] in
theorem crossLeftLimitComponent_hasWkpBound
    (h : ∀ j, eigenvectorResolventChartWkpRegularity g r s (idxOf j) K)
    (α : M) (P : TensorCompIdx (E := E) r (s + 1)) :
    CutoffWkpBound (I := I) α K (fun j => eigenvectorCrossLeftWkpControl g r s (idxOf j) α K)
      (fun j => (crossLeftLimitComponent g r s (idxOf j) α P : EuclN → ℝ)) := by
  have hb := eigenvectorCovGrad_pou_hasWkpBound g r s idxOf K h
  refine tensorL2ChartComponentCutoff_hasWkpBound (I := I) g r (s + 1)
    (fun j => tensorCovGradL2Compl g r s (eigenvectorResolvent g r s (idxOf j)))
    α P K _ (fun j β Q => (hb β Q).1 j) fun β hβ Q => ?_
  exact ((hb β Q).mono Set.Subset.rfl (B := fun j =>
    eigenvectorCrossLeftWkpControl g r s (idxOf j) α K) (fun j =>
      Finset.single_le_sum (f := covGradAggregate g r s (idxOf j) K)
        (fun _ _ => zero_le) hβ)).2.2

end Families

section CrossRightWkpNormBound

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)

omit [CompleteSpace E] in
theorem wkpNorm_crossRightLimitComponent_le
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          ∑ β ∈ transportChartCenters (I := I) (M := M) α,
            ∑ Q : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                    (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (eigenvectorResolvent (I := I) (M := M)
                        g r s i))
                    β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β) := by
  obtain ⟨C, hC, hb⟩ := (crossRightLimitComponent_hasWkpBound g r s (fun _ : Unit => i) K
    (fun _ => h_pou) α P).2.2.uniform
  exact ⟨C, hC, hb ()⟩

end CrossRightWkpNormBound

section CrossRightWkpNormBoundUniform

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (K : ℕ)

omit [CompleteSpace E] in
theorem wkpNorm_crossRightLimitComponent_le_uniform
    (h_pou : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((crossRightLimitComponent (I := I) (M := M)
                g r s i α P :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            ∑ β ∈ transportChartCenters (I := I) (M := M) α,
              ∑ Q : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                  (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β) := by
  exact (crossRightLimitComponent_hasWkpBound g r s id K h_pou α P).2.2.uniform

end CrossRightWkpNormBoundUniform

section CrossRotationWkpNormBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)

omit [CompleteSpace E] in
theorem wkpNorm_crossLeftLimitComponent_le
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) (P : TensorCompIdx (E := E) r (s + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((crossLeftLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          ∑ β ∈ transportChartCenters (I := I) (M := M) α,
            ((∑ Q : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                  (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                      (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β))
              + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
                  ∑ Q : TensorCompIdx (E := E) r s,
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                            (eigenvectorResolvent (I := I) (M := M)
                              g r s i))
                          β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                          EuclN → ℝ) y)
                      (chartTargetEuclid (I := I) (M := M) β')) := by
  obtain ⟨C, hC, hb⟩ := (crossLeftLimitComponent_hasWkpBound g r s (fun _ : Unit => i) K
    (fun _ => h_pou) α P).2.2.uniform
  exact ⟨C, hC, hb ()⟩

end CrossRotationWkpNormBounds

section CrossRotationWkpNormBoundsUniform

variable (g : SmoothRiemannianMetric I M) (r s : ℕ) (K : ℕ)

omit [CompleteSpace E] in
theorem wkpNorm_crossLeftLimitComponent_le_uniform
    (h_pou : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) (P : TensorCompIdx (E := E) r (s + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((crossLeftLimitComponent (I := I) (M := M)
                g r s i α P :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            ∑ β ∈ transportChartCenters (I := I) (M := M) α,
              ((∑ Q : TensorCompIdx (E := E) r s,
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                    (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
                        (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                          (eigenvectorResolvent (I := I) (M := M)
                            g r s i))
                        β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                        EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) β))
                + ∑ β' ∈ transportChartCenters (I := I) (M := M) β,
                    ∑ Q : TensorCompIdx (E := E) r s,
                      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                        (fun y => ((tensorL2ChartComponent (I := I) (M := M)
                            g r s
                            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                              (eigenvectorResolvent (I := I)
                                (M := M) g r s i))
                            β' Q :
                            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                            EuclN → ℝ) y)
                        (chartTargetEuclid (I := I) (M := M) β')) := by
  exact (crossLeftLimitComponent_hasWkpBound g r s id K h_pou α P).2.2.uniform

end CrossRotationWkpNormBoundsUniform

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
