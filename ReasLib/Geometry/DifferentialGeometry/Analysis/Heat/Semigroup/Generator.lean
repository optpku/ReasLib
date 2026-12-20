/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Smoothing.Spectral.IteratedDomain
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.Spectral
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

lemma oneMinusLapHeat_one_apply
    (g : SmoothRiemannianMetric I M) (t : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    oneMinusLapHeat g 1 t u =
      heatSemigroup g t u +
        heatPower g 1 t u := by
  rw [oneMinusLapHeat_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_smul]
  rw [heatPower, HilbertBasis.heatPower_zero]
  rfl

lemma heatSemigroupExplicitLift_zero_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (t : ℝ)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupExplicitLift g 0 t u_0 ∈
      laplacianDomain g := by
  simpa using heatSemigroupExplicitLift_mem g 0 t u_0

theorem laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    laplacianOp g
        ⟨heatSemigroupExplicitLift g 0 t u_0,
          heatSemigroupExplicitLift_zero_mem_laplacianDomain
            (I := I) (M := M) g t u_0⟩ =
      -(heatPower g 1 t u_0) := by
  have h := H1ComplToLp_heatSemigroupExplicitLift g 0 ht u_0
  simp only [heatSemigroupExplicitLift, pow_zero, one_apply_eq_self] at h ⊢
  rw [laplacianOp_resolvent, h, oneMinusLapHeat_one_apply]
  abel

theorem hasDerivAt_heatSemigroup_eq_laplacianOp
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    HasDerivAt (fun s : ℝ => heatSemigroup g s u_0)
      (laplacianOp g
        ⟨heatSemigroupExplicitLift g 0 t u_0,
          heatSemigroupExplicitLift_zero_mem_laplacianDomain
            (I := I) (M := M) g t u_0⟩)
      t := by
  rw [laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one g ht]
  simpa using! ((resolventHilbertEigenbasisSigma g).hasDerivAt_heatSemigroup
    (fun i => EigenIdx.lambda_nonneg i) ht).clm_apply (hasDerivAt_const t u_0)

end HeatEquation
end Analysis
end DifferentialGeometry

end
