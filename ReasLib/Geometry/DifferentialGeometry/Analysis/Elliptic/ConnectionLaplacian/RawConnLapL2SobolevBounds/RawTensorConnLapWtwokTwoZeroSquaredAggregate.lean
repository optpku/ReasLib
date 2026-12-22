/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Section.L2Bound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Locality

open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- If every squared component norm is controlled by the energy of its chart,
Cauchy–Schwarz over the chart and component indices bounds the squared global norm.
One factor of the number of components comes from Cauchy–Schwarz and one from
summing the common bound for the components in each chart. -/
protected theorem Internal.wtwokTwoNorm_zero_rawTensorConnLap_sq_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s)
    (energy : M → ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ (i : Fin r → Fin (Module.finrank ℝ E)) (j : Fin s → Fin (Module.finrank ℝ E)),
        (eLpNorm (tensorChartComp (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T) α i j) 2
          ((volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α))) ^ 2 ≤
            K * energy α) :
    (wtwokTwoNorm (I := I) (M := M) g 0 (rawTensorConnLapSmooth (I := I) g r s T)) ^ 2 ≤
      ((chartAtlasPOUFinset (I := I) (M := M)).card : ℝ≥0∞) *
        (Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))) : ℝ≥0∞) ^ 2 * K *
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), energy α := by
  classical
  let S := chartAtlasPOUFinset (I := I) (M := M)
  let IJ := (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))
  let U : Finset IJ := Finset.univ
  let F : M × IJ → ℝ≥0∞ := fun p =>
    eLpNorm (tensorChartComp (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T) p.1 p.2.1 p.2.2) 2
      ((volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) p.1))
  have hsum : wtwokTwoNorm (I := I) (M := M) g 0
      (rawTensorConnLapSmooth (I := I) g r s T) = ∑ p ∈ S ×ˢ U, F p := by
    rw [wtwokTwoNorm_eq_finset_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show U = Finset.univ ×ˢ Finset.univ from rfl, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact wkpNorm_zero (d := Module.finrank ℝ E) 2 _ _
  have hsq : ∑ p ∈ S ×ˢ U, F p ^ 2 ≤ (U.card : ℝ≥0∞) * (K * ∑ α ∈ S, energy α) := by
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    calc
      _ ≤ ∑ _ ∈ U, K * energy α := Finset.sum_le_sum fun ij _ => h α hα ij.1 ij.2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  refine (Internal.ennreal_sq_finset_sum_le_card_mul_finset_sum_sq (S ×ˢ U) F).trans ?_
  refine (mul_le_mul_right hsq _).trans_eq ?_
  rw [Finset.card_product, Nat.cast_mul]
  simp only [U, Finset.card_univ, S, IJ]
  ring

end DifferentialGeometry.Analysis.Elliptic
