/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartitionOfUnitySobolev.WeakPartials
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartitionOfUnitySobolev.LeibnizCrossTerm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartitionOfUnitySobolev.ChristoffelTerm
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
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

omit [CompleteSpace E] in
/-- In coordinates the covariant derivative is the sum of a weak partial, a
cutoff correction and a Christoffel term. Their common scaling cancels with
the eigenvalue when passing back to the resolvent. -/
theorem eigenvectorCovGrad_pou_hasWkpBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s) (K : ℕ)
    (h : ∀ j, eigenvectorResolventChartWkpRegularity (I := I) g r s (idxOf j) K)
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1)) :
    CutoffWkpBound (I := I) β K (fun j => covGradAggregate g r s (idxOf j) K β)
      (fun j => (tensorL2ChartComponent (I := I) g r (s + 1)
        (tensorCovGradL2Compl g r s (eigenvectorResolvent g r s (idxOf j))) β Q' : EuclN → ℝ)) := by
  let P : TensorCompIdx (E := E) r s := (Q'.1, Matrix.vecTail Q'.2)
  let A := fun j => scaledCovGradAggregate g r s (idxOf j) K β
  have hs := cutoffWkpBound_closed (I := I) β K A
  have hK := chartCutoffSupport_subset_cutoffChartKernelEuclid (I := I) β
  have h₁ := eigenvectorChartWeakPartial_hasWkpBound g r s idxOf K h β P (Q'.2 0)
  have h₂ := covGradPouLeibnizCrossLimit_hasWkpBound g r s idxOf K h β P (Q'.2 0)
  have h₃ := covGradChristoffelLimit_hasWkpBound g r s idxOf K h β P (Q'.2 0)
  have hsum := hs.add (hs.sub (h₁.mono hK fun _ => le_rfl) h₂) (h₃.mono hK fun _ => le_rfl)
  refine hsum.const_mul_of_ae_eq (by norm_num) (chartTargetEuclid_isOpen (I := I) β)
    (fun j => (idxOf j).fst.val) (fun j => ?_) fun j => ?_
  · have he := eigenvectorCovGrad_pou_chartComponent_ae_eq g r s (idxOf j) β Q'
    have hm := Lp.coeFn_smul (idxOf j).fst.val⁻¹ (tensorL2ChartComponent (I := I) g r (s + 1)
      (tensorCovGradL2Compl g r s (eigenvectorResolvent g r s (idxOf j))) β Q')
    filter_upwards [he, hm] with y hy hy'
    exact (mul_inv_cancel_left₀ (idxOf j).fst.val_ne_zero _).symm.trans
      (congrArg ((idxOf j).fst.val * ·) (hy'.symm.trans hy))
  · dsimp only [A, scaledCovGradAggregate]
    rw [Real.norm_of_nonneg (idxOf j).fst.val_pos.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (idxOf j).fst.val_pos.le,
      mul_inv_cancel₀ (idxOf j).fst.val_ne_zero, ENNReal.ofReal_one, one_mul]

omit [CompleteSpace E] in
theorem eigenvectorCovGrad_pou_memWkp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (K : ℕ)
    (h_pou_phi : ∀ (β : M) (Q : TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r s
            (TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (β : M) (Q' : TensorCompIdx (E := E) r (s + 1)) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (tensorCovGradL2Compl (I := I) (M := M) g r s
            (eigenvectorResolvent (I := I) (M := M) g r s i)) β Q' :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β) := by
  exact (eigenvectorCovGrad_pou_hasWkpBound g r s (fun _ : Unit => i) K
    (fun _ => h_pou_phi) β Q').1 ()

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
