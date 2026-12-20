/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.HeatEvolution
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral

open Bundle
open scoped Manifold ContDiff
open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The maximal regularity solution operator has norm at most one.
Transport by the spectral equivalence preserves the full time H¹ norm. -/
theorem tensor_spectral_laplacian_l2_maximal_regularity_contraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {T : ℝ} (hT : 0 < T) :
    let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
    let ψ := tensorHsZeroEquivL2 (I := I) (M := M) hc
    let Φ : timeL2 (TensorHs (I := I) (M := M) g r s 0) T →L[ℝ]
        timeL2 (TensorL2 r s g) T :=
      ψ.toLinearIsometry.toContinuousLinearMap.compLpL 2 (timeMeasure T)
    ∃ SolutionOp : timeL2 (TensorL2 r s g) T →L[ℝ] timeH1 (TensorL2 r s g) T,
      ‖SolutionOp‖ ≤ 1 ∧
      (∀ f : timeL2 (TensorL2 r s g) T,
        (SolutionOp f).initial = (0 : TensorL2 r s g)) ∧
      ∃ SolutionField : timeL2 (TensorL2 r s g) T →L[ℝ]
          timeL2 (TensorHs (I := I) (M := M) g r s ((0 : ℝ) + 2)) T,
        ‖SolutionField‖ ≤ 1 + T ∧
        (∀ f : timeL2 (TensorL2 r s g) T,
          Φ (timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (0 : ℝ) ≤ 0 + 2 by norm_num) (SolutionField f)) =
            timeH1.toTimeL2 (TensorL2 r s g) T (SolutionOp f)) ∧
        ∃ LapField : timeL2 (TensorHs (I := I) (M := M) g r s ((0 : ℝ) + 2)) T →L[ℝ]
            timeL2 (TensorL2 r s g) T,
          LapField = Φ.comp (timeScaleLaplacian (I := I) (M := M)
            (g := g) (r := r) (s := s) 0) ∧
          ∀ f : timeL2 (TensorL2 r s g) T,
            (SolutionOp f).deriv = LapField (SolutionField f) + f := by
  dsimp only
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
  let ψ := tensorHsZeroEquivL2 (I := I) (M := M) h_compact
  let Φ : timeL2 (TensorHs (I := I) (M := M) g r s 0) T →L[ℝ] timeL2 (TensorL2 r s g) T :=
    (ψ.toLinearIsometry.toContinuousLinearMap).compLpL 2 (timeMeasure T)
  let Φsymm : timeL2 (TensorL2 r s g) T →L[ℝ] timeL2 (TensorHs (I := I) (M := M) g r s 0) T :=
    (ψ.symm.toLinearIsometry.toContinuousLinearMap).compLpL 2 (timeMeasure T)
  have hnorm : ∀ f, ‖Φsymm f‖ = ‖f‖ :=
    (ψ.symm.compLp 2 (timeMeasure T)).norm_map
  have hcancel : ∀ f, Φ (Φsymm f) = f :=
    (ψ.compLp 2 (timeMeasure T)).apply_symm_apply
  let A := maximalRegularityOpCLM 0 h_compact hT
  let S := maximalRegularitySolutionFieldCLM 0 h_compact hT.le
  let P := timeH1.map (T := T) ψ.toLinearIsometry.toContinuousLinearMap
  refine ⟨P ∘L A ∘L Φsymm, ?_, ?_, S ∘L Φsymm, ?_, ?_, Φ ∘L timeScaleLaplacian 0, rfl, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    change ‖P (A (Φsymm f))‖ ≤ _
    rw [one_mul, timeH1.norm_map_isometry]
    exact (maximalRegularityOp_norm_le_self h_compact hT (Φsymm f)).trans_eq (hnorm f)
  · intro f
    exact ψ.map_zero
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    exact (maximalRegularityOp_norm_Ha2_le h_compact hT (Φsymm f)).trans_eq
      (congrArg ((1 + T) * ·) (hnorm f))
  · intro f
    change Φ (timeL2Inclusion (show (0 : ℝ) ≤ 0 + 2 by norm_num) (S (Φsymm f))) =
      (P (A (Φsymm f))).toFunL2
    rw [timeH1.toFunL2_map]
    exact congrArg Φ (maximalRegularitySolutionField_toTimeL2 hT h_compact (Φsymm f))
  · intro f
    have h := congrArg Φ (maximalRegularityOp_solves h_compact hT (Φsymm f))
    rw [map_add, hcancel] at h
    exact h

theorem tensor_spectral_laplacian_l2_maximal_regularity
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {T : ℝ} (hT : 0 < T) :
    let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
    let ψ := tensorHsZeroEquivL2 (I := I) (M := M) hc
    let Φ : timeL2 (TensorHs (I := I) (M := M) g r s 0) T →L[ℝ]
        timeL2 (TensorL2 r s g) T :=
      ψ.toLinearIsometry.toContinuousLinearMap.compLpL 2 (timeMeasure T)
    ∃ SolutionOp : timeL2 (TensorL2 r s g) T →L[ℝ] timeH1 (TensorL2 r s g) T,
      ‖SolutionOp‖ ≤ 2 ∧
      (∀ f : timeL2 (TensorL2 r s g) T,
        (SolutionOp f).initial = (0 : TensorL2 r s g)) ∧
      ∃ SolutionField : timeL2 (TensorL2 r s g) T →L[ℝ]
          timeL2 (TensorHs (I := I) (M := M) g r s ((0 : ℝ) + 2)) T,
        ‖SolutionField‖ ≤ 1 + T ∧
        (∀ f : timeL2 (TensorL2 r s g) T,
          Φ (timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (0 : ℝ) ≤ 0 + 2 by norm_num) (SolutionField f)) =
            timeH1.toTimeL2 (TensorL2 r s g) T (SolutionOp f)) ∧
        ∃ LapField : timeL2 (TensorHs (I := I) (M := M) g r s ((0 : ℝ) + 2)) T →L[ℝ]
            timeL2 (TensorL2 r s g) T,
          LapField = Φ.comp (timeScaleLaplacian (I := I) (M := M)
            (g := g) (r := r) (s := s) 0) ∧
          ∀ f : timeL2 (TensorL2 r s g) T,
            (SolutionOp f).deriv = LapField (SolutionField f) + f := by
  obtain ⟨A, hA, h⟩ := tensor_spectral_laplacian_l2_maximal_regularity_contraction g r s hT
  exact ⟨A, hA.trans (by norm_num), h⟩

end DifferentialGeometry.Analysis.Parabolic
