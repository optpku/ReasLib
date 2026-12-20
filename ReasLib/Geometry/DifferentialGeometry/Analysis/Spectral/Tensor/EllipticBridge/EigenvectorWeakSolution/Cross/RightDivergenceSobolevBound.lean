/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartSobolevBounds.VanishingOffKernel
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section Controls

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)
  (α : M) (K : ℕ)

def eigenvectorCrossRightLimitWkpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s,
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((crossRightLimitComponent (I := I) (M := M)
          g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)

def eigenvectorCutoffPartialLimitWkpNormSum : ℝ≥0∞ :=
  ∑ P : TensorCompIdx (E := E) r s,
    ∑ l : Fin (Module.finrank ℝ E),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => ((cutoffPartialLpLimit (I := I) (M := M)
            g r s i α P l :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)

end Controls

omit [CompleteSpace E] in
theorem crossRightGradCoeffDivLimit_hasWkpBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h : ∀ j, eigenvectorResolventChartWkpRegularity g r s (idxOf j) K) :
    CutoffWkpBound (I := I) α K
      (fun j => eigenvectorCrossRightLimitWkpNormSum g r s (idxOf j) α K +
        eigenvectorCutoffPartialLimitWkpNormSum g r s (idxOf j) α K)
      (fun j => crossRightGradCoeffDivLimit g r s (idxOf j) α P₀) := by
  let Ω := chartTargetEuclid (I := I) α
  let A := fun j => eigenvectorCrossRightLimitWkpNormSum g r s (idxOf j) α K +
    eigenvectorCutoffPartialLimitWkpNormSum g r s (idxOf j) α K
  have hΩ := chartTargetEuclid_isOpen (I := I) α
  have hK := cutoffChartKernelEuclid_isCompact (I := I) α
  have hs := cutoffWkpBound_closed (I := I) α K A
  refine crossRightGradCoeffDivLimit_of_smoothLinearCombination g r s idxOf α P₀ hs ?_ ?_
  · intro P
    refine HasWkpBound.of_le hΩ hK
      (fun j => crossRightLimitComponent_memWkp g r s (idxOf j) α P K (h j))
      (fun j => tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
        (I := I) g r s _ α P) fun j => ?_
    let N := fun R => iteratedWeakSobolevNorm K 2 (crossRightLimitComponent g r s (idxOf j) α R) Ω
    exact (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ P)).trans le_self_add
  · intro P l
    refine HasWkpBound.of_le hΩ hK
      (fun j => cutoffPartialLpLimit_memWkp g r s (idxOf j) α P l K (h j))
      (fun j => cutoffPartialLpLimit_ae_zero_off_cutoffChartKernelEuclid g r s (idxOf j) α P l)
      fun j => ?_
    let N := fun R k => iteratedWeakSobolevNorm K 2 (cutoffPartialLpLimit g r s (idxOf j) α R k) Ω
    refine le_trans ?_ le_add_self
    exact (Finset.single_le_sum (f := N P) (fun _ _ => zero_le) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun R => ∑ k, N R k) (fun _ _ => zero_le) (Finset.mem_univ P))

omit [CompleteSpace E] in
theorem wkpNorm_crossRightGradCoeffDivLimit_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (crossRightGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          ((∑ P : TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                ((crossRightLimitComponent (I := I) (M := M)
                    g r s i α P :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
                (chartTargetEuclid (I := I) (M := M) α))
            + (∑ P : TensorCompIdx (E := E) r s,
                ∑ l : Fin (Module.finrank ℝ E),
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    ((cutoffPartialLpLimit (I := I) (M := M)
                        g r s i α P l :
                        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                        EuclN → ℝ)
                    (chartTargetEuclid (I := I) (M := M) α))) := by
  obtain ⟨C, hC, hb⟩ := (crossRightGradCoeffDivLimit_hasWkpBound g r s
    (fun _ : Unit => i) α P₀ K (fun _ => h_pou)).2.2.uniform
  exact ⟨C, hC, hb ()⟩

omit [CompleteSpace E] in
theorem wkpNorm_crossRightGradCoeffDivLimit_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (crossRightGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal C *
            ((∑ P : TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                  ((crossRightLimitComponent (I := I) (M := M)
                      g r s i α P :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
                  (chartTargetEuclid (I := I) (M := M) α))
              + (∑ P : TensorCompIdx (E := E) r s,
                  ∑ l : Fin (Module.finrank ℝ E),
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                      ((cutoffPartialLpLimit (I := I) (M := M)
                          g r s i α P l :
                          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                          EuclN → ℝ)
                      (chartTargetEuclid (I := I) (M := M) α))) := by
  exact (crossRightGradCoeffDivLimit_hasWkpBound g r s id α P₀ K h_pou).2.2.uniform

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
