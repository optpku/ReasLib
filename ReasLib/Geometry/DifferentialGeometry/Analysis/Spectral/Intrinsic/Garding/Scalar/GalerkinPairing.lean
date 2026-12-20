/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.TameBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.FiniteSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem cc_a2_closure
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    (hsmall :
      MetricRealization.metricCauchySchwarzBound
        (I := I) q k ((1 : ℝ) / 4)) (n : ℕ) :
    ∃ Cmid : ℝ, 0 ≤ Cmid ∧
      ∀ (S : Finset
          (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
            (I := I) (M := M) q 0 0))
        (T : TensorHs (I := I) (M := M) q 0 0 0)
        (hT : (Function.support T.coeff).Finite),
        hT.toFinset ⊆ S →
          2 * ∑ i ∈ S,
              tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                (T.coeff i *
                  tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator
                      (I := I) (M := M) q 0 0)
                    (SmoothCcTensor.toL2
                      (scalarLapDiffCc (I := I) q h
                        (tensorHsSmoothRepr (I := I) (M := M) T hT))) i) ≤
            ((5 : ℝ) / 3) *
                (∑ i ∈ S,
                  tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
                    (T.coeff i) ^ 2) +
              Cmid *
                (∑ i ∈ S,
                  tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                    (T.coeff i) ^ 2) := by
  obtain ⟨Clap, hClap_nn, hlap⟩ :=
    cc_lap_pair (I := I) (M := M) q h k htie
      (by norm_num : ((1 : ℝ) / 4) < 1)
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4) hsmall n
  obtain ⟨D, hD, hfinite⟩ := finite_cc_energy_le q 0 n
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) hClap_nn (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [show 2 * ((1 : ℝ) / 3 + 1 / 2) = 5 / 3 by norm_num] at hfinite
  rw [show ((1 : ℝ) / 4) / (1 - 1 / 4) = 1 / 3 by norm_num] at hlap
  exact ⟨D, hD, fun S T hT hsub => hfinite S T hT hsub _ (hlap _)⟩

end DifferentialGeometry.Analysis.Spectral

end
