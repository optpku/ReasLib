/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Pushforward
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartitionOfUnitySobolev.ComponentNormComparison
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [CompleteSpace E] in
theorem covGradPouLeibnizCrossLimit_hasWkpBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s) (K : ℕ)
    (h : ∀ j, eigenvectorResolventChartWkpRegularity (I := I) g r s (idxOf j) K)
    (β : M) (P : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :
    CutoffWkpBound (I := I) β K (fun j => scaledCovGradAggregate g r s (idxOf j) K β)
      (fun j => covGradPouLeibnizCrossLimit (I := I) g r s (idxOf j) β P k) := by
  have hpou_support : tsupport
      ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H β).source :=
    chartAtlasPOU_isSubordinate I M β
  have hpou_pushed_smooth : ContDiff ℝ ∞
      (chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.contDiff_chartPushedRaw
      (I := I) (M := M)
      (chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯).contMDiff hpou_support
  let A := fun j => scaledCovGradAggregate g r s (idxOf j) K β
  let u := fun j => tensorResolventEigenbasisVec
    (tensorResolventL2_isCompactOperator (I := I) g r s) (idxOf j)
  refine (cutoffWkpBound_closed (I := I) β K A).mul
    (euclidPartial_contDiff (E := E) hpou_pushed_smooth k).contDiffOn ?_
  refine tensorL2ChartComponentCutoff_hasWkpBound (I := I) g r s u β P K A
    (fun j β' Q => (eigenvectorVec_pou_memWkp (I := I) g r s
        (idxOf j) (K + 1) (h j) β' Q).le_of_le (Nat.le_succ K)) ?_
  intro β' hβ' Q
  refine ENNReal.HasPolynomialBound.of_le fun j => ?_
  obtain ⟨_, hb⟩ := eigenvectorVec_pou_memWkp_and_wkpNorm_le (I := I) g r s
    (idxOf j) (K + 1) β' Q (h j β' Q)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (idxOf j).fst.val_pos.le)] at hb
  exact (wkpNorm_mono_order (Nat.le_succ K) _ _).trans (hb.trans
    (mul_le_mul_right (chartCompNorm_transport_le_covGradAggregate
      (I := I) g r s (idxOf j) K hβ' Q) _))

omit [CompleteSpace E] in
lemma covGradPouLeibnizCrossLimit_memWkp_and_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K 2
        (covGradPouLeibnizCrossLimit (I := I) (M := M)
          g r s i β P k)
        (chartTargetEuclid (I := I) (M := M) β) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (covGradPouLeibnizCrossLimit (I := I) (M := M)
              g r s i β P k)
            (chartTargetEuclid (I := I) (M := M) β)
          ≤ ENNReal.ofReal C *
            covGradAggregate (I := I) (M := M) g r s i K β := by
  have h := covGradPouLeibnizCrossLimit_hasWkpBound (I := I) g r s
    (fun _ : Unit => i) K (fun _ => h_pou_phi) β P k
  obtain ⟨C, hC, hb⟩ := h.uniform_mul
  exact ⟨h.1 (), (i.fst.val)⁻¹ * C, mul_nonneg (inv_nonneg.mpr i.fst.val_pos.le) hC, hb ()⟩

omit [CompleteSpace E] in
lemma covGradPouLeibnizCrossLimit_wkpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (K : ℕ)
    (h_pou_phi : ∀ (i : TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (covGradPouLeibnizCrossLimit (I := I) (M := M)
              g r s i β P k)
            (chartTargetEuclid (I := I) (M := M) β)
          ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
            covGradAggregate (I := I) (M := M) g r s i K β := by
  exact (covGradPouLeibnizCrossLimit_hasWkpBound (I := I) g r s id K h_pou_phi β P k).uniform_mul

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
