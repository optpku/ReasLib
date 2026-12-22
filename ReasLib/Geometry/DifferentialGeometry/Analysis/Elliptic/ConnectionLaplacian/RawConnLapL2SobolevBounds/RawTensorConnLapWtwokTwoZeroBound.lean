/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.RawConnLapL2SobolevBounds.RawTensorConnLapWtwokTwoZeroSquaredAggregate

open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Combine chartwise squared estimates into one finite bound, uniform in the tensor.
Taking the supremum in `ℝ≥0∞` over the finite chart set also handles the empty set,
whose supremum is zero. -/
protected theorem Internal.wtwokTwoNorm_zero_rawTensorConnLap_le_of_chart_bounds
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {energy : SmoothCcTensor g r s → M → ℝ≥0∞} (N : SmoothCcTensor g r s → ℝ≥0∞)
    (hN : ∀ T, (N T) ^ 2 = ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), energy T α)
    (h : ∀ α : M, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ (T : SmoothCcTensor g r s)
        (i : Fin r → Fin (Module.finrank ℝ E)) (j : Fin s → Fin (Module.finrank ℝ E)),
        (eLpNorm (tensorChartComp (I := I) (M := M) g r s
          (rawTensorConnLapSmooth (I := I) g r s T) α i j) 2
          ((volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α))) ^ 2 ≤
            K * energy T α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ T : SmoothCcTensor g r s,
      wtwokTwoNorm (I := I) (M := M) g 0 (rawTensorConnLapSmooth (I := I) g r s T) ≤
        C * N T := by
  classical
  choose K hK hbound using h
  let S := chartAtlasPOUFinset (I := I) (M := M)
  let d := Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
    (Fin s → Fin (Module.finrank ℝ E)))
  let C₂ : ℝ≥0∞ := (S.card : ℝ≥0∞) * (d : ℝ≥0∞) ^ 2 * S.sup K
  have hsup : S.sup K ≠ ⊤ := by
    apply ne_of_lt
    exact (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ⊤)).2 fun α _ =>
      lt_top_iff_ne_top.mpr (hK α)
  have hC₂ : C₂ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))) hsup
  refine ⟨C₂ ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₂, ?_⟩
  intro T
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp
  have hroot : (C₂ ^ (1 / 2 : ℝ)) ^ 2 = C₂ := by
    rw [← ENNReal.rpow_natCast (C₂ ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, hroot, hN]
  apply Internal.wtwokTwoNorm_zero_rawTensorConnLap_sq_le (I := I) g r s T (energy T) (S.sup K)
  intro α hα i j
  exact (hbound α T i j).trans (mul_le_mul_left (Finset.le_sup (f := K) hα) _)

end DifferentialGeometry.Analysis.Elliptic
