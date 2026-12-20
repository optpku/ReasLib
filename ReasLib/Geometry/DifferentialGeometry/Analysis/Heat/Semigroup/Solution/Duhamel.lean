/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Semigroup.Defs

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
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Laplacian.Spectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def mildSolution
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (t : ℝ) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  duhamel (heatSemigroup g) u_0 f t

@[simp]
theorem mildSolution_zero
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    mildSolution g u_0 f 0 = u_0 := by
  exact duhamel_zero (heatSemigroup g) u_0 f

theorem mildSolution_zero_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (t : ℝ) :
    mildSolution g u_0 (fun _ => 0) t =
      heatSemigroup g t u_0 := by
  simp [mildSolution, duhamel]

theorem mildSolution_add_initial
    (g : SmoothRiemannianMetric I M)
    (u_0 v_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (t : ℝ) :
    mildSolution g (u_0 + v_0) f t =
      mildSolution g u_0 f t +
        mildSolution g v_0 (fun _ => 0) t := by
  rw [mildSolution_zero_forcing]
  simp only [mildSolution, duhamel, map_add]
  abel

theorem mildSolution_smul_initial
    (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (t : ℝ) :
    mildSolution g (c • u_0) f t =
      c • mildSolution g u_0 (fun _ => 0) t +
        mildSolution g 0 f t := by
  simp [mildSolution, duhamel]

theorem mildSolution_add_forcing
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (f h : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : Continuous f) (hh : Continuous h)
    {t : ℝ} (ht : 0 ≤ t) :
    mildSolution g u_0 (fun s => f s + h s) t =
      mildSolution g u_0 f t +
        mildSolution g 0 h t := by
  simp only [mildSolution, duhamel, map_zero, zero_add, map_add]
  rw [intervalIntegral.integral_add (duhamel_integrable (heatSemigroup g) hf ht)
    (duhamel_integrable (heatSemigroup g) hh ht), add_assoc]

theorem mildSolution_continuous
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hf : Continuous f) :
    ContinuousOn (mildSolution g u_0 f) (Set.Ici (0 : ℝ)) := by
  exact duhamel_continuousOn (heatSemigroup g) u_0 hf

theorem mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (i : EigenIdx g) :
    ⟪resolventHilbertEigenbasisSigma g i,
      mildSolution g u_0 f t⟫_ℝ =
      Real.exp (-(EigenIdx.lambda i) * t) *
        ⟪resolventHilbertEigenbasisSigma g i, u_0⟫_ℝ +
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(EigenIdx.lambda i) * (t - s)) *
          ⟪resolventHilbertEigenbasisSigma g i, f s⟫_ℝ := by
  simpa only [HilbertBasis.repr_apply_apply] using!
    abstractSpectralDuhamel_repr_apply (resolventHilbertEigenbasisSigma g)
      (fun j => EigenIdx.lambda_nonneg j) u_0 hf ht i

theorem hasDerivAt_mildSolution_inner_basis
    (g : SmoothRiemannianMetric I M)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (i : EigenIdx g) :
    HasDerivAt
      (fun s : ℝ =>
        ⟪resolventHilbertEigenbasisSigma g i,
          mildSolution g u_0 f s⟫_ℝ)
      (-(EigenIdx.lambda i) *
        ⟪resolventHilbertEigenbasisSigma g i,
          mildSolution g u_0 f t⟫_ℝ +
        ⟪resolventHilbertEigenbasisSigma g i, f t⟫_ℝ)
      t := by
  simpa only [HilbertBasis.repr_apply_apply] using!
    abstractSpectralDuhamel_hasDerivAt_repr_apply (resolventHilbertEigenbasisSigma g)
      (fun j => EigenIdx.lambda_nonneg j) u_0 hf ht i

end HeatEquation
end Analysis
end DifferentialGeometry

end
